#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Збірка бази камер для застосунку «Камери швидкості» (запускається GitHub Actions раз на добу).
build_camera_base v2.3

Що нового у v2.3:
  Захист від випадково стертих камер. Якщо камера зникла з мапи МВС, скрипт звіряє її
  з текстовою таблицею на тій самій сторінці МВС:
    - є в таблиці   -> камера лишається в базі (координати з попередньої бази);
    - немає в таблиці -> камеру прибрано, як і раніше;
    - таблиця недоступна -> камера лишається до наступної вдалої звірки.
  Рядок таблиці, який уже зайнятий камерою з мапи, вдруге не рахується, тому заміна
  приладу (новий серійний номер на тому ж місці) не створює дубля.
  Одноразово повертаються 34 камери, що зникли з мапи МВС 30.12.2026 (SEED_2026_12_30).
  У meta.json додано поле table_check (підсумок звірки). Формат cameras.json не змінився.

Що нового у v2.2:
  Історія змін: окремий файл changes.json (поруч із meta.json) зі списком останніх
  HISTORY_MAX змін бази, найновіша — перша. Нова зміна додається на початок, найстаріша
  відкидається. Файл переписується лише тоді, коли база справді змінилась.
  Застосунок цей файл не читає; його читає Home Assistant.

Що нового у v2.1:
  У meta.json додано поле last_change: підсумок останньої зміни вмісту бази
  (додано / прибрано / змінено камер) і перелік змін людською мовою
  (наприклад, «отримала обмеження швидкості 50 км/год, якого раніше не було»).
  Поле оновлюється лише тоді, коли база справді змінилась; інакше переноситься
  з попереднього meta.json. Застосунок це поле не читає, формат cameras.json не змінився.

Що змінилось у v2.0:
  Основне джерело — офіційна карта МВС «Адреси камер фотовідеофіксації та дозволена
  швидкість руху» (Google My Maps, яку МВС вбудовує на свою сторінку). Там усі робочі
  камери з точними GPS-координатами. OpenStreetMap тепер використовується тільки для
  обмежень швидкості (maxspeed): для кожної камери МВС береться maxspeed найближчої
  точки OSM у радіусі SPEED_MATCH_M.

Як отримуються дані МВС (по черзі, поки щось не спрацює):
  1. KML карти:   https://www.google.com/maps/d/kml?mid=<MID>&forcekml=1
  2. сторінка embed карти (розбір _pageData) — запасний варіант;
  3. якщо обидва не відповіли — пробує знайти новий mid на сторінці МВС
     (на випадок, якщо МВС замінило карту) і повторює 1–2.

Захист від битих даних: камер МВС має бути не менше MIN_ABS_COUNT і не менше
MIN_RATIO від попередньої бази МВС. Якщо не так — стара база НЕ перезаписується,
скрипт завершується з кодом 2. Якщо OSM недоступний — maxspeed береться з
попередньої бази, а збірка продовжується.

Формат cameras.json не змінився (GeoJSON, ті самі поля), застосунок міняти не треба.
Поле osm_id лишено як ідентифікатор для сумісності; для камер МВС воно має вигляд
"mvs/<серійний номер>".

Тільки стандартна бібліотека Python 3.8+.

Запуск:
    python build_camera_base_v2.3.py --out docs
Тест без інтернету:
    python build_camera_base_v2.3.py --out docs --mvs-file "збережена сторінка або kml" \
        --osm-file overpass.json --table-file "сторінка МВС.html"
"""

import argparse
import hashlib
import json
import math
import os
import re
import sys
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
from functools import lru_cache
from html.parser import HTMLParser

VERSION = "2.3"

MVS_MID = "14SmaBRAck6Ei7MKT_fDhI5ZJZNp_-NI"
MVS_PAGE = ("https://mvs.gov.ua/katalog-poslug/servisi-ta-poslugi-organiv-sistemi-vnutrisnix-sprav/"
            "avtofotovideofiksaciia-porusen-pdr/adresi-kamer-fotovideofiksaciyi-ta-dozvolena-svidkist-ruxu")
KML_URL = "https://www.google.com/maps/d/kml?mid={mid}&forcekml=1"
EMBED_URL = "https://www.google.com/maps/d/embed?mid={mid}"

OVERPASS_ENDPOINTS = [
    "https://overpass-api.de/api/interpreter",
    "https://overpass.kumi.systems/api/interpreter",
    "https://maps.mail.ru/osm/tools/overpass/api/interpreter",
]
OVERPASS_QUERY = """
[out:json][timeout:180];
area["ISO3166-1"="UA"][admin_level=2]->.ua;
(
  node["highway"="speed_camera"](area.ua);
  node["enforcement"="maxspeed"](area.ua);
  way["enforcement"="maxspeed"](area.ua);
);
out center tags;
"""

MIN_ABS_COUNT = 200     # у МВС зараз ~426; менше 200 — точно збій
MIN_RATIO = 0.80        # не менше 80% від попередньої бази МВС
SPEED_MATCH_M = 150     # радіус пошуку maxspeed в OSM, метри
MOVE_MIN_M = 5          # зміщення координат менше цього не вважається зміною
CHANGE_ITEMS_MAX = 40   # скільки змін максимум перелічувати в meta.json

TABLE_MIN_ROWS = 200    # у таблиці МВС зараз 495 рядків; менше 200 — таблиця не прочиталась
TABLE_MIN_SCORE = 0.60  # мінімальна схожість адреси камери з рядком таблиці (0..1)
SAME_PLACE_M = 30       # без таблиці: нова камера ближче цього і з тим же напрямком = заміна

CAMERAS_FILE = "cameras.json"
META_FILE = "meta.json"
CHANGES_FILE = "changes.json"
HISTORY_MAX = 10        # скільки останніх змін бази зберігати в changes.json
FORMAT_VERSION = 1
SOURCE_KIND = "mvs"
SOURCE_TEXT = ("Камери: МВС України (адреси камер фотовідеофіксації); "
               "обмеження швидкості: © OpenStreetMap contributors, ODbL")

F_REGION = "Область/місто"
F_DEVICE = "Назва та серійний № ПК"
F_PLACE = "Місце розташування приладу контролю"
F_DIR = "Напрямок спрямування приладу"
F_GPS = "GPS координати"

UA = f"CameraAlert-base-builder/{VERSION} (+https://github.com/{os.environ.get('GITHUB_REPOSITORY', 'local')})"


# 34 камери з бази 29.12.2026, які 30.12.2026 зникли з мапи МВС, але лишились у таблиці МВС.
# Використовуються один раз: після першої вдалої збірки v2.3 вони вже є в самій базі.
SEED_2026_12_30 = json.loads(r"""[
{"type":"Feature","geometry":{"type":"Point","coordinates":[32.24194,48.577228]},"properties":{"osm_id":"mvs/Expert-FS_E19089391","maxspeed":"50","name":"м. Кропивницький, вул. Холодноярська, 196","direction":"вул. Короленка"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[32.286923,48.52071]},"properties":{"osm_id":"mvs/Expert-FS_E75053531","maxspeed":"50","name":"м. Кропивницький, вул. Полтавська, 40","direction":"пл. Дружби народів"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[32.25648,48.492737]},"properties":{"osm_id":"mvs/Expert-FS_E75053645","maxspeed":"50","name":"м. Кропивницький, вул. Яновського, 65","direction":"вул. Святослава Хороброго"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[26.64087,50.609055]},"properties":{"osm_id":"mvs/HOAG-50_055-01_25","name":"М-06 Київ-Чоп 299+873","direction":"м. Київ"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[26.64094,50.608738]},"properties":{"osm_id":"mvs/HOAG-50_062-01_25","name":"М-06 Київ-Чоп 299+894","direction":"м. Рівне"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.4535291,50.4796486]},"properties":{"osm_id":"mvs/КАСКАД_001-1118","maxspeed":"50","name":"м. Київ, вул. Олени Теліги, 37","direction":"вул. Ольжича"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.530181,50.456731]},"properties":{"osm_id":"mvs/КАСКАД_002-1118","maxspeed":"50","name":"м. Київ, Набережне шосе, 4","direction":"міст Метро"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.593149,50.417382]},"properties":{"osm_id":"mvs/КАСКАД_003-1118","maxspeed":"50","name":"м. Київ, Дніпровська набережна / вул. Причальна","direction":"вул. Березняківська"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.6256135,50.4674773]},"properties":{"osm_id":"mvs/КАСКАД_004-1118","maxspeed":"50","name":"м. Київ, вул. Братиславська, 18","direction":"просп. Броварський"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.4554829,50.4313361]},"properties":{"osm_id":"mvs/КАСКАД_005-1118","maxspeed":"50","name":"м. Київ, Чоколівський бульвар, 24","direction":"Севастопольська площа"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.5409262,50.4921092]},"properties":{"osm_id":"mvs/КАСКАД_007-0519","maxspeed":"50","name":"м. Київ, Північний міст на Лівий берег","direction":"Лівий берег"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.6013444,50.4528325]},"properties":{"osm_id":"mvs/КАСКАД_008-0519","maxspeed":"50","name":"м. Київ, просп. Броварський / М.Лівобережна","direction":"м. Лівобережна"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.6100714,50.4556115]},"properties":{"osm_id":"mvs/КАСКАД_009-0519","maxspeed":"50","name":"м. Київ, просп. Броварський/ вул. Будівельників","direction":"м. Дарниця"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.5408259,50.4923218]},"properties":{"osm_id":"mvs/КАСКАД_010-0519","maxspeed":"50","name":"м. Київ, Північний міст на Правий берег","direction":"Правий берег"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.5912394,50.3946486]},"properties":{"osm_id":"mvs/КАСКАД_011-0519","maxspeed":"50","name":"м. Київ, Південний міст на лівий берег","direction":"Правий берег"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.5905166,50.3950089]},"properties":{"osm_id":"mvs/КАСКАД_012-0519","maxspeed":"50","name":"м. Київ, Південний міст на правий берег","direction":"Лівий берег"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.5081673,50.507666]},"properties":{"osm_id":"mvs/КАСКАД_013-0519","maxspeed":"50","name":"м. Київ, просп. Володимира Івасюка, 25","direction":"вул. Левка Лук'яненка"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.6196292,50.5216466]},"properties":{"osm_id":"mvs/КАСКАД_014-0519","maxspeed":"50","name":"м. Київ, просп. Червоної Калини, 56","direction":"вул. Костянтина Данькевича"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.6160431,50.5150838]},"properties":{"osm_id":"mvs/КАСКАД_015-0519","maxspeed":"50","name":"м. Київ, просп. Червоної Калини, 65","direction":"бульв. Володимира Висоцького"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.5490728,50.4203276]},"properties":{"osm_id":"mvs/КАСКАД_016-0519","maxspeed":"50","name":"м. Київ, бульв. Миколи Міхновського, 36","direction":"м. Дружби Народів"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.5462852,50.4190492]},"properties":{"osm_id":"mvs/КАСКАД_017-0519","maxspeed":"50","name":"м. Київ, бульв. Миколи Міхновського, 27","direction":"вул. Старонаводницька"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.5610036,50.3279389]},"properties":{"osm_id":"mvs/КАСКАД_018-0519","maxspeed":"50","name":"м. Київ, Столичне шосе, 58","direction":"м.Обухів"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.5607995,50.3281354]},"properties":{"osm_id":"mvs/КАСКАД_019-0519","maxspeed":"50","name":"м. Київ, Столичне шосе, 58","direction":"м.Київ"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.6817913,50.4026917]},"properties":{"osm_id":"mvs/КАСКАД_020-1219","maxspeed":"50","name":"м. Київ, Харківська площа (лівий проїзд)","direction":"м. Бориспіль"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.6827804,50.4023084]},"properties":{"osm_id":"mvs/КАСКАД_021-0519","maxspeed":"50","name":"м. Київ, Харківська площа (правий проїзд)","direction":"м. Бориспіль"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.6176337,50.4781378]},"properties":{"osm_id":"mvs/КАСКАД_292-1221","maxspeed":"50","name":"м. Київ, вул. Братиславська, 9Г","direction":"вул. Осипа Мандельштама"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.5968052,50.5106667]},"properties":{"osm_id":"mvs/КАСКАД_293-1221","maxspeed":"50","name":"м. Київ, вул. Рональда Рейгана, 32","direction":"пр.Червоної Калини"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.4393993,50.5042093]},"properties":{"osm_id":"mvs/КАСКАД_294-1221","maxspeed":"50","name":"м. Київ, вул. Наталії Ужвій, 1","direction":"вул. Новомостицька"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.4382479,50.504729]},"properties":{"osm_id":"mvs/КАСКАД_295-1221","maxspeed":"50","name":"м. Київ, просп. Правди, 58","direction":"вул. Світлицького"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.458702,50.5051573]},"properties":{"osm_id":"mvs/КАСКАД_296-1221","maxspeed":"50","name":"м. Київ, вул. Ярослава Івашкевича, 5","direction":"вул. Пріорська"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.4594983,50.5050907]},"properties":{"osm_id":"mvs/КАСКАД_297-1221","maxspeed":"50","name":"м. Київ, вул. Автозаводська, 24/1","direction":"вул. Коноплянська"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.5005338,50.3903425]},"properties":{"osm_id":"mvs/КАСКАД_298-1221","maxspeed":"50","name":"м. Київ, просп. Голосіївський, 96 (в напрямку вул. Маричанська)","direction":"вул. Маричанська"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.5009376,50.3903294]},"properties":{"osm_id":"mvs/КАСКАД_299-1221","maxspeed":"50","name":"м. Київ, просп. Голосіївський, 96 (в напрямку вул. Виставкова)","direction":"вул. Виставкова"}},
{"type":"Feature","geometry":{"type":"Point","coordinates":[30.6037906,50.5017015]},"properties":{"osm_id":"mvs/КАСКАД_301-1221","maxspeed":"50","name":"м. Київ, вул. Рональда Рейгана, 9","direction":"пр. Червоної Калини"}}
]""")


def log(msg):
    print(msg, file=sys.stderr, flush=True)


def now_iso():
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def http_get(url, timeout=60):
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept-Language": "uk"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


# ---------------------------------------------------------------- МВС: розбір

def clean(s):
    return re.sub(r"\s+", " ", (s or "")).strip()


def parse_kml(raw):
    """KML з Google My Maps -> список словників {lat, lon, поля...}."""
    root = ET.fromstring(raw)
    ns = {"k": root.tag.split("}")[0].strip("{")} if root.tag.startswith("{") else {}
    p = "k:" if ns else ""
    out = []
    for pm in root.iter(("{%s}" % ns["k"] if ns else "") + "Placemark"):
        coord = pm.find(f".//{p}Point/{p}coordinates", ns)
        if coord is None or not (coord.text or "").strip():
            continue
        lon, lat = [float(v) for v in coord.text.strip().split(",")[:2]]
        rec = {"lat": lat, "lon": lon}
        for d in pm.findall(f".//{p}ExtendedData/{p}Data", ns):
            v = d.find(f"{p}value", ns)
            rec[d.get("name")] = v.text if v is not None else None
        nm = pm.find(f"{p}name", ns)
        if nm is not None and nm.text:
            rec.setdefault("_name", nm.text)
        out.append(rec)
    return out


def parse_embed(text):
    """Сторінка embed / збережена сторінка МВС -> список словників (з _pageData)."""
    m = re.search(r'_pageData = "(.*?)";', text, re.S)
    if not m:
        raise ValueError("немає _pageData")
    data = json.loads(json.loads('"' + m.group(1) + '"'))
    out = []

    def walk(x):
        if isinstance(x, list):
            if (len(x) >= 6 and isinstance(x[0], str) and re.fullmatch(r"[0-9A-F]{16}", x[0])
                    and isinstance(x[1], list) and isinstance(x[5], list)):
                lat, lon = x[1][0][0]
                rec = {"lat": float(lat), "lon": float(lon)}
                blocks = [x[5][0]] if x[5] else []
                if len(x[5]) > 3 and x[5][3]:
                    blocks += x[5][3]
                for fld in blocks:
                    if fld and isinstance(fld, list) and isinstance(fld[0], str):
                        v = fld[1]
                        rec[fld[0]] = v[0] if v and v[0] is not None else (v[2] if v and len(v) > 2 else None)
                out.append(rec)
                return
            for y in x:
                walk(y)

    walk(data)
    return out


def parse_any(raw):
    head = raw[:2000].lstrip()
    if head.startswith(b"<?xml") or b"<kml" in head:
        return parse_kml(raw)
    return parse_embed(raw.decode("utf-8", "replace"))


def read_mvs_file(path):
    """Локальний файл: kml, html (з папкою *_files поруч) або zip збереженої сторінки."""
    import zipfile
    if path.lower().endswith(".zip"):
        with zipfile.ZipFile(path) as z:
            for i in z.infolist():
                b = z.read(i) if not i.is_dir() else b""
                if b"_pageData" in b and b"GPS" in b:
                    return parse_any(b)
        raise ValueError("у zip немає карти МВС")
    files = [path]
    side = os.path.splitext(path)[0] + "_files"
    if os.path.isdir(side):
        files += [os.path.join(dp, f) for dp, _, fs in os.walk(side) for f in fs]
    for f in files:
        with open(f, "rb") as fh:
            b = fh.read()
        if b"<kml" in b[:2000] or (b"_pageData" in b and b"GPS" in b):
            return parse_any(b)
    raise ValueError("не знайдено даних карти МВС")


def fetch_mvs_mid(mid):
    for kind, url in (("KML", KML_URL), ("embed", EMBED_URL)):
        u = url.format(mid=mid)
        for attempt in (1, 2):
            try:
                log(f"МВС: {kind} {u} (спроба {attempt})")
                recs = parse_any(http_get(u, timeout=90))
                if recs:
                    log(f"  отримано {len(recs)} камер")
                    return recs
                raise ValueError("0 камер")
            except Exception as exc:
                log(f"  не вдалося: {exc}")
                time.sleep(10)
    return None


def find_mid_on_mvs_page():
    try:
        log(f"МВС: шукаю mid карти на {MVS_PAGE}")
        html = http_get(MVS_PAGE, timeout=60).decode("utf-8", "replace")
        mids = re.findall(r"maps/d/(?:u/\d+/)?(?:embed|viewer|edit)\?mid=([A-Za-z0-9_\-]+)", html)
        return mids[0] if mids else None
    except Exception as exc:
        log(f"  сторінка МВС недоступна: {exc}")
        return None


def fetch_mvs():
    recs = fetch_mvs_mid(MVS_MID)
    if recs:
        return recs, MVS_MID
    new_mid = find_mid_on_mvs_page()
    if new_mid and new_mid != MVS_MID:
        log(f"УВАГА: на сторінці МВС інший mid карти: {new_mid} — оновіть MVS_MID у скрипті.")
        recs = fetch_mvs_mid(new_mid)
        if recs:
            return recs, new_mid
    return None, None


# ---------------------------------------------------------------- OSM: maxspeed

def fetch_overpass():
    body = urllib.parse.urlencode({"data": OVERPASS_QUERY}).encode("utf-8")
    for url in OVERPASS_ENDPOINTS:
        for attempt in (1, 2):
            try:
                log(f"OSM: {url} (спроба {attempt})")
                req = urllib.request.Request(url, data=body, method="POST", headers={
                    "User-Agent": UA, "Content-Type": "application/x-www-form-urlencoded"})
                with urllib.request.urlopen(req, timeout=240) as r:
                    data = json.loads(r.read().decode("utf-8"))
                if "elements" in data:
                    return data
            except Exception as exc:
                log(f"  не вдалося: {exc}")
                time.sleep(20 if attempt == 1 else 5)
    return None


def osm_speed_points(data):
    pts = []
    for el in (data or {}).get("elements", []):
        sp = (el.get("tags") or {}).get("maxspeed")
        if not sp or not str(sp).strip().isdigit():
            continue
        if el.get("type") == "node":
            lat, lon = el.get("lat"), el.get("lon")
        else:
            c = el.get("center") or {}
            lat, lon = c.get("lat"), c.get("lon")
        if lat is not None and lon is not None:
            pts.append((float(lat), float(lon), str(sp).strip()))
    return pts


def dist_m(a, b, c, d):
    r = math.radians
    return 6371000 * math.hypot(r(d - b) * math.cos(r((a + c) / 2)), r(c - a))


def nearest_speed(lat, lon, pts):
    best, bd = None, SPEED_MATCH_M
    for la, lo, sp in pts:
        if abs(la - lat) > 0.003 or abs(lo - lon) > 0.005:
            continue
        d = dist_m(lat, lon, la, lo)
        if d <= bd:
            best, bd = sp, d
    return best


# ---------------------------------------------------------------- збірка

def make_id(rec):
    dev = clean(rec.get(F_DEVICE))
    serial = re.sub(r"[^0-9A-Za-zА-Яа-яІіЇїЄєҐґ\-]+", "_", dev).strip("_")
    return "mvs/" + (serial or f"{rec['lat']:.5f}_{rec['lon']:.5f}")


def build_geojson(recs, speed_pts, old_speed_by_id):
    feats, seen = [], set()
    speed_from_osm = speed_from_old = 0
    for rec in recs:
        lat, lon = rec["lat"], rec["lon"]
        if not (44.0 < lat < 52.6 and 22.0 < lon < 40.5):
            continue
        fid = make_id(rec)
        base, n = fid, 2
        while fid in seen:            # однаковий серійний номер — додаємо суфікс
            fid, n = f"{base}#{n}", n + 1
        seen.add(fid)
        props = {"osm_id": fid}
        sp = nearest_speed(lat, lon, speed_pts) if speed_pts else None
        if sp:
            speed_from_osm += 1
        elif fid in old_speed_by_id:
            sp = old_speed_by_id[fid]
            speed_from_old += 1
        if sp:
            props["maxspeed"] = sp
        place = clean(rec.get(F_PLACE) or rec.get("_name"))
        if place:
            props["name"] = place
        direction = clean(rec.get(F_DIR))
        if direction:
            props["direction"] = direction
        region = clean(rec.get(F_REGION))
        if region:
            props["region"] = region
        feats.append({
            "type": "Feature",
            "geometry": {"type": "Point", "coordinates": [round(lon, 7), round(lat, 7)]},
            "properties": props,
        })
    feats.sort(key=lambda f: f["properties"]["osm_id"])
    log(f"maxspeed: з OSM {speed_from_osm}, з попередньої бази {speed_from_old}, "
        f"без обмеження {len(feats) - speed_from_osm - speed_from_old}")
    return {"type": "FeatureCollection", "source": SOURCE_TEXT, "features": feats}


def to_bytes(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def _dist_m(a, b):
    """Відстань між двома точками [lon, lat] у метрах."""
    lon1, lat1 = math.radians(a[0]), math.radians(a[1])
    lon2, lat2 = math.radians(b[0]), math.radians(b[1])
    h = (math.sin((lat2 - lat1) / 2) ** 2
         + math.cos(lat1) * math.cos(lat2) * math.sin((lon2 - lon1) / 2) ** 2)
    return 2 * 6371000.0 * math.asin(min(1.0, math.sqrt(h)))


def _speed_txt(v):
    return f"{v} км/год"


def describe_changes(old_base, new_base, ts, returned=()):
    """Порівнює стару й нову бази за osm_id. Повертає словник last_change."""
    def index(base):
        res = {}
        for f in (base or {}).get("features", []):
            pr = f.get("properties", {}) or {}
            fid = pr.get("osm_id")
            if fid:
                res[fid] = (pr, (f.get("geometry") or {}).get("coordinates") or [0, 0])
        return res

    old, new = index(old_base), index(new_base)
    items = []
    added = removed = changed = 0

    for fid in sorted(set(new) - set(old)):
        pr, _ = new[fid]
        added += 1
        text = "камеру повернуто (зникла з мапи МВС, але є в таблиці МВС)" if fid in returned else "нова камера"
        if pr.get("maxspeed"):
            text += f", обмеження швидкості {_speed_txt(pr['maxspeed'])}"
        items.append({"kind": "added", "name": pr.get("name", fid), "text": text})

    for fid in sorted(set(old) - set(new)):
        pr, _ = old[fid]
        removed += 1
        items.append({"kind": "removed", "name": pr.get("name", fid), "text": "камеру прибрано з бази"})

    for fid in sorted(set(old) & set(new)):
        (po, co), (pn, cn) = old[fid], new[fid]
        parts = []
        so, sn = po.get("maxspeed"), pn.get("maxspeed")
        if so != sn:
            if not so:
                parts.append(f"отримала обмеження швидкості {_speed_txt(sn)}, якого раніше не було")
            elif not sn:
                parts.append(f"обмеження швидкості {_speed_txt(so)} прибрано")
            else:
                parts.append(f"обмеження швидкості змінено: {so} → {_speed_txt(sn)}")
        if po.get("name") != pn.get("name"):
            parts.append(f"назву змінено (було: «{po.get('name', '')}»)")
        if po.get("direction") != pn.get("direction"):
            parts.append(f"напрямок змінено: «{po.get('direction', '')}» → «{pn.get('direction', '')}»")
        d = _dist_m(co, cn)
        if d >= MOVE_MIN_M:
            parts.append(f"координати зміщено на {int(round(d))} м")
        if parts:
            changed += 1
            items.append({"kind": "changed", "name": pn.get("name", fid), "text": "; ".join(parts)})

    return {
        "at": ts,
        "added": added,
        "removed": removed,
        "changed": changed,
        "summary": f"+{added} / −{removed} / змінено {changed}",
        "items_total": len(items),
        "items": items[:CHANGE_ITEMS_MAX],
    }


# ---------------------------------------------------------------- таблиця МВС: звірка

class _TableParser(HTMLParser):
    """Рядки всіх таблиць сторінки МВС: (населений пункт або "", [тексти комірок])."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.rows, self.section, self.text = [], "", ""
        self.depth, self.row, self.cell = 0, None, None

    def handle_starttag(self, tag, attrs):
        if tag == "table":
            if self.depth == 0:
                titles = re.findall(r"у\s+межах\s+((?:м|с|смт)\.?\s*[^\n]+)", self.text)
                self.section = clean(titles[-1]) if titles else ""
                self.text = ""
            self.depth += 1
        elif self.depth and tag == "tr":
            self.row, self.cell = [], None
        elif self.depth and tag in ("td", "th") and self.row is not None:
            self.cell = []
        elif self.cell is not None:
            if tag in ("br", "p", "div"):
                self.cell.append(" ")
        elif not self.depth and tag in ("p", "h1", "h2", "h3", "h4", "div", "figure"):
            self.text += "\n"

    def handle_endtag(self, tag):
        if tag == "table" and self.depth:
            self.depth -= 1
        elif tag in ("td", "th") and self.cell is not None:
            self.row.append(clean("".join(self.cell)))
            self.cell = None
        elif tag == "tr" and self.row is not None:
            if self.row:
                self.rows.append((self.section, self.row))
            self.row = None

    def handle_data(self, data):
        if self.cell is not None:
            self.cell.append(data)
        elif not self.depth:
            self.text += data


_LAT = str.maketrans("ABCEHIKMOPTXYabceikmoptxy", "АВСЕНІКМОРТХУавсеікмортху")
_STOP = {"вул", "вулиця", "вулиці", "вулиць", "просп", "проспект", "проспекту", "пр", "прт", "пркт",
         "пров", "бульв", "бульвар", "перехр", "перехрестя", "перех", "у", "в", "на", "до", "та", "і",
         "з", "м", "с", "смт", "пл", "площа", "площі", "напрямку", "напрямок", "біля", "корп"}
_KM = re.compile(r"(\d{1,4})\s*\+\s*(\d{3})(?!\d)")
_ROAD = re.compile(r"\b([МНРТ])\s*-?\s*(\d{2})(?:\s*-\s*(\d{2}))?(?!\d)")


@lru_cache(maxsize=None)
def _norm(s):
    s = clean(s).translate(_LAT)
    return re.sub(r"['’ʼ`‘]", "", s)


@lru_cache(maxsize=None)
def _tokens(*parts):
    """Значущі слова адреси (перші 5 літер — щоб не заважали відмінки) і номери."""
    s = " ".join(_norm(p) for p in parts if p).lower()
    s = re.sub(r"\bпр-к?т\b", " ", s)
    s = re.sub(r"(\d)-?([а-яіїєґ])(?![а-яіїєґ])", r"\1\2", s)     # 38-А = 38а
    return frozenset(w[:5] for w in re.findall(r"[0-9a-zа-яіїєґ]+", s) if w not in _STOP)


@lru_cache(maxsize=None)
def _split_dir(s):
    """Адреса з напрямком у дужках -> (адреса, напрямок). Примітки після напрямку відкидає."""
    m = re.search(r"\((?:у|в)\s+(?:\w+\s+)?напрямку\s+([^()]*)\)?", s)
    return (s[:m.start()], m.group(1)) if m else (s, "")


def _dice(a, b):
    return 2.0 * len(a & b) / (len(a) + len(b)) if a and b else 0.0


@lru_cache(maxsize=None)
def _road_key(s):
    """('М-06', '299+873') або None, якщо в тексті немає кілометра."""
    s = _norm(s)
    km = _KM.findall(s)
    if not km:
        return None
    road = _ROAD.search(s.upper())
    idx = "-".join(x for x in road.groups() if x) if road else ""
    return idx, f"{int(km[-1][0])}+{km[-1][1]}"


def parse_mvs_table(raw):
    """HTML сторінки МВС -> список рядків таблиць, придатних для порівняння."""
    p = _TableParser()
    p.feed(raw.decode("utf-8", "replace") if isinstance(raw, bytes) else raw)
    out = []
    for section, cells in p.rows:
        if not any(re.search(r"\d\s*км\s*/\s*год", c) for c in cells):
            continue                                    # шапка таблиці
        if section:
            addr, direction = _split_dir(cells[0])
            out.append({"city": _norm(section).lower(), "key": None, "addr": _tokens(addr),
                        "dir": _tokens(direction), "tok": _tokens(cells[0]), "text": f"{section}, {cells[0]}"})
        elif len(cells) >= 3:
            key = _road_key(f"{cells[0]} {cells[2]}")
            if key:
                m = re.search(r"(?:у напрямку|приладу)\s+([^()]+)\)?\s*$", cells[1])
                out.append({"city": "", "key": key, "tok": _tokens(m.group(1) if m else ""),
                            "text": " ".join(cells[:3])})
    return out


def _score(place, direction, row):
    """Схожість камери з рядком таблиці: 0 — точно не вона, 1 — повний збіг."""
    if row["key"]:
        key = _road_key(place)
        if not key or key[1] != row["key"][1]:
            return 0.0
        if key[0] and row["key"][0] and key[0] != row["key"][0]:
            return 0.0
        return 0.7 + 0.3 * _dice(_tokens(direction), row["tok"])
    city, pl = row["city"].replace(" ", ""), _norm(place).lower().replace(" ", "")
    if not pl.startswith(city):
        return 0.0
    address = re.sub(r"^\s*(?:м|с|смт)\.?\s*" + re.escape(re.sub(r"^(?:м|с|смт)\.?\s*", "", row["city"])),
                     " ", _norm(place).lower())
    addr = _tokens(_split_dir(address)[0])
    num_a = {t for t in addr if t[0].isdigit()}
    num_b = {t for t in row["addr"] if t[0].isdigit()}
    if num_a and num_b and not num_a & num_b:
        return 0.0                                      # різні номери будинків
    return max(_dice(_tokens(address, direction), row["tok"]),
               0.8 * _dice(addr, row["addr"]) + 0.2 * _dice(_tokens(direction), row["dir"]))


def match_table(cams, rows, free):
    """Розподіляє вільні рядки таблиці між камерами один-до-одного, найсхожіші — першими.
    cams — [(ключ, місце, напрямок)]. Повертає {ключ: номер рядка}; зайняті прибирає з free."""
    pairs = []
    for key, place, direction in cams:
        for i in free:
            sc = _score(place, direction, rows[i])
            if sc >= TABLE_MIN_SCORE:
                pairs.append((-sc, str(key), i, key))
    pairs.sort(key=lambda x: x[:3])
    res = {}
    for _, _, i, key in pairs:
        if key not in res and i in free:
            res[key] = i
            free.discard(i)
    return res


def fetch_mvs_table(table_file=None):
    """Рядки таблиці МВС або None, якщо сторінка недоступна чи не схожа на себе."""
    for attempt in (1, 2, 3):
        try:
            if table_file:
                with open(table_file, "rb") as f:
                    raw = f.read()
            else:
                log(f"Таблиця МВС: {MVS_PAGE} (спроба {attempt})")
                raw = http_get(MVS_PAGE, timeout=60)
            rows = parse_mvs_table(raw)
            if len(rows) < TABLE_MIN_ROWS:
                raise ValueError(f"лише {len(rows)} рядків")
            log(f"  прочитано {len(rows)} рядків")
            return rows
        except Exception as exc:
            log(f"  не вдалося: {exc}")
            if table_file:
                break
            time.sleep(10)
    return None


def _cam_row(f):
    pr = f["properties"]
    return pr["osm_id"], pr.get("name", ""), pr.get("direction", "")


def keep_missing(geo, old_features, rows, speed_pts):
    """Повертає в geo камери, що зникли з мапи МВС, але підтверджені таблицею.
    Повертає (збережені, прибрані) — списки камер."""
    now = {f["properties"]["osm_id"] for f in geo["features"]}
    old_ids = {f["properties"]["osm_id"] for f in old_features}
    missing = [f for f in old_features if f["properties"]["osm_id"] not in now]
    if not missing:
        return [], []

    if rows is not None:
        free = set(range(len(rows)))
        match_table([_cam_row(f) for f in geo["features"]], rows, free)
        found = match_table([_cam_row(f) for f in missing], rows, free)
        keep = [f for f in missing if f["properties"]["osm_id"] in found]
    else:
        fresh = [f for f in geo["features"] if f["properties"]["osm_id"] not in old_ids]

        def replaced(f):
            a = _tokens(f["properties"].get("direction"))
            return any(_dist_m(f["geometry"]["coordinates"], n["geometry"]["coordinates"]) <= SAME_PLACE_M
                       and _dice(a, _tokens(n["properties"].get("direction"))) >= 0.5 for n in fresh)
        keep = [f for f in missing if not replaced(f)]

    kept_ids = {f["properties"]["osm_id"] for f in keep}
    for f in keep:
        lon, lat = f["geometry"]["coordinates"]
        sp = nearest_speed(lat, lon, speed_pts) if speed_pts else None
        props = dict(f["properties"])
        if sp:
            props["maxspeed"] = sp
        geo["features"].append({"type": "Feature", "geometry": f["geometry"], "properties": props})
    geo["features"].sort(key=lambda f: f["properties"]["osm_id"])
    return keep, [f for f in missing if f["properties"]["osm_id"] not in kept_ids]


def gh_warning(msg):
    """Жовте попередження на сторінці запуску GitHub Actions."""
    if os.environ.get("GITHUB_ACTIONS") == "true":
        print(f"::warning::{msg}", flush=True)


def read_json(path):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def write_atomic(path, data_bytes):
    tmp = path + ".tmp"
    with open(tmp, "wb") as f:
        f.write(data_bytes)
    os.replace(tmp, path)


def main():
    ap = argparse.ArgumentParser(description="Збірка бази камер (МВС + maxspeed з OSM)")
    ap.add_argument("--out", default="docs")
    ap.add_argument("--mvs-file", help="тест: KML / збережена сторінка МВС / zip замість інтернету")
    ap.add_argument("--osm-file", help="тест: відповідь Overpass (json) замість інтернету")
    ap.add_argument("--table-file", help="тест: збережена сторінка МВС з таблицею замість інтернету")
    args = ap.parse_args()

    out_dir = os.path.abspath(args.out)
    os.makedirs(out_dir, exist_ok=True)
    cameras_path = os.path.join(out_dir, CAMERAS_FILE)
    meta_path = os.path.join(out_dir, META_FILE)
    changes_path = os.path.join(out_dir, CHANGES_FILE)

    old_meta = read_json(meta_path) or {}
    old_base = read_json(cameras_path) or {}
    old_is_mvs = old_meta.get("source_kind") == SOURCE_KIND
    old_count = int(old_meta.get("count") or 0) if old_is_mvs else 0
    old_sha = old_meta.get("sha256") or ""
    old_speed_by_id = {}
    if old_is_mvs:
        for f in old_base.get("features", []):
            pr = f.get("properties", {})
            if pr.get("maxspeed"):
                old_speed_by_id[pr.get("osm_id")] = pr["maxspeed"]

    # 1. Камери МВС
    if args.mvs_file:
        log(f"МВС з файлу: {args.mvs_file}")
        recs, mid = read_mvs_file(args.mvs_file), MVS_MID
    else:
        recs, mid = fetch_mvs()
    if not recs:
        log("ПОМИЛКА: дані МВС недоступні. База не змінена.")
        return 2

    # 2. Обмеження швидкості з OSM (не обов'язково)
    if args.osm_file:
        with open(args.osm_file, "r", encoding="utf-8") as f:
            osm = json.load(f)
    else:
        osm = fetch_overpass()
    if osm is None:
        log("OSM недоступний — maxspeed беру з попередньої бази.")
    speed_pts = osm_speed_points(osm)

    geo = build_geojson(recs, speed_pts, old_speed_by_id)
    map_count = len(geo["features"])
    log(f"Камер на мапі МВС: {map_count} (попередня база: {old_count or '—'})")
    if map_count < MIN_ABS_COUNT:
        log(f"ПОМИЛКА: камер на мапі менше {MIN_ABS_COUNT}. База не змінена.")
        return 2

    # 3. Звірка зниклих камер із таблицею МВС
    old_features = list(old_base.get("features", [])) if old_is_mvs else []
    returned = set()
    if not old_meta.get("table_check"):                 # перша збірка v2.3
        have = {f["properties"]["osm_id"] for f in old_features}
        seed = [f for f in SEED_2026_12_30 if f["properties"]["osm_id"] not in have]
        returned = {f["properties"]["osm_id"] for f in seed}
        old_features += seed
    rows = fetch_mvs_table(args.table_file)
    kept, dropped = keep_missing(geo, old_features, rows, speed_pts)
    count = len(geo["features"])
    how = "є в таблиці МВС" if rows is not None else "таблиця МВС недоступна, перевірити не вдалося"
    if kept:
        log(f"Зникли з мапи, але лишені в базі ({how}): {len(kept)}")
        for f in kept:
            log(f"  [лишено] {f['properties'].get('name')}")
        gh_warning(f"{len(kept)} камер немає на мапі МВС, але їх лишено в базі ({how}).")
    for f in dropped:
        log(f"  [прибрано] {f['properties'].get('name')}")
    if rows is None:
        gh_warning("Таблиця на сторінці МВС недоступна: зниклі камери не звірено.")
    log(f"Камер у базі: {count}" + (f"; рядків у таблиці МВС: {len(rows)}" if rows is not None else ""))

    # Без таблиці різке зменшення мапи перевірити нічим — тоді базу не чіпаємо.
    checked = count if rows is not None else map_count
    if old_count and checked < old_count * MIN_RATIO:
        log(f"ПОМИЛКА: камер {checked} — менше {int(MIN_RATIO * 100)}% від {old_count}. База не змінена.")
        return 2

    # 4. Запис
    payload = to_bytes(geo)
    sha = hashlib.sha256(payload).hexdigest()
    ts = now_iso()
    last_change = old_meta.get("last_change")
    if sha == old_sha and os.path.exists(cameras_path):
        log("Дані не змінились — cameras.json не переписую.")
        data_updated_at = old_meta.get("data_updated_at") or ts
    else:
        if old_is_mvs and old_base.get("features"):
            last_change = describe_changes(old_base, geo, ts, returned)
            log(f"Зміни: {last_change['summary']}")
            for it in last_change["items"]:
                log(f"  [{it['kind']}] {it['name']}: {it['text']}")
            if last_change["items_total"] > 0:
                old_hist = read_json(changes_path) or {}
                events = [e for e in old_hist.get("events", []) if isinstance(e, dict)]
                events = ([last_change] + events)[:HISTORY_MAX]
                write_atomic(changes_path, to_bytes({
                    "format": 1,
                    "updated_at": ts,
                    "history_max": HISTORY_MAX,
                    "events": events,
                }))
                log(f"changes.json: записано, подій в історії: {len(events)}")
        write_atomic(cameras_path, payload)
        data_updated_at = ts
        log(f"cameras.json оновлено ({len(payload)} байт).")

    meta = {
        "format": FORMAT_VERSION,
        "count": count,
        "sha256": sha,
        "size_bytes": len(payload),
        "data_updated_at": data_updated_at,
        "checked_at": ts,
        "source": SOURCE_TEXT,
        "source_kind": SOURCE_KIND,
        "mvs_mid": mid,
        "osm_speed_ok": osm is not None,
        "builder": f"build_camera_base v{VERSION}",
        "table_check": {
            "ok": rows is not None,
            "rows": len(rows) if rows is not None else 0,
            "map_count": map_count,
            "kept": len(kept),
            "dropped": len(dropped),
        },
    }
    if last_change:
        meta["last_change"] = last_change
    write_atomic(meta_path, to_bytes(meta))
    log(f"meta.json записано: {count} камер, sha256 {sha[:12]}…")
    return 0


if __name__ == "__main__":
    sys.exit(main())

# build_camera_base v2.3
