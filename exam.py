import itertools
import math
import re
import time
import unicodedata
from datetime import datetime
from difflib import SequenceMatcher

import pandas as pd
from selenium import webdriver
from selenium.webdriver.chrome.service import Service
from selenium.webdriver.common.keys import Keys
from selenium.webdriver.common.by import By
from selenium.webdriver.support.ui import Select, WebDriverWait

# ===================== CONFIG =====================
URL = "https://teacher.ednuva.com/quizzes/joins"

# ⏰ من وقت كام لوقت كام (بنفس شكل الجدول: 15-12-2026 02:20pm)
START_TIME = "18-12-2026 03:45pm"
END_TIME   = "18-12-2026 05:08pm"
TIME_FORMAT = "%d-%m-%Y %I:%M%p"

DRIVER_PATH = r"C:\chromedriver\chromedriver.exe"

# حدود التصحيح (نسبة تطابق الكلمات مع الإجابة الصحيحة)
FULL_THRESHOLD = 0.85   # من هنا: الدرجة كاملة
HALF_THRESHOLD = 0.50   # من هنا: نص الدرجة، وأقل منها صفر

# الإجابات الصحيحة للامتحان التاني (رقم السؤال -> نص).
#  - لو السؤال ليه أكتر من إجابة مقبولة اكتبهم في قائمة [ ... ] والكود ياخد الأحسن.
#  - ("نص", HALF_CAP) معناها: الإجابة دي مقبولة بس بحد أقصى نص الدرجة.
#  - السطور اللي شكلها "A: ..." بيتحسب فيها ترتيب A و B و C (لو اتبدلوا = نص).
#  - "letters: A, C" معناها إن الإجابة حروف (الطالب يكتب A and C).
#  - أي سؤال مش هنا بيقارن بإجابة الصفحة.
HALF_CAP = 0.7
# أنواع المفاتيح:
#   "نص"                      مقارنة كلمات (الأخطاء الإملائية بتتعدّى، والاسم = الصيغة)
#   "B: FeCl2\nC: H2S"        حروف تسمية (لو اتبدلوا = نص)
#   "has: أ / ب ; ج"           لازم (أ أو ب) و ج
#   "near: صيغة / E => لون"    لازم يكونوا جنب بعض
#   "order: أ < ب"             الترتيب
#   "eq: معادلات"              كل معادلة بتتقارن بأحسن مقطع في الإجابة
#   {"parts": [(وزن, مفتاح), ...]}  سؤال من أجزاء a و b و c (الوزن = عدد العناصر)
#   "last: 0.2 ± 0.001"       الناتج النهائي للحسبة (آخر رقم أو الرقم بعد آخر =)
#   "numset: 1, 3, 5"         مجموعة أرقام مكتوبة بفاصلة/&/and (بتتجاهل ترقيم الخطوات 1- 2- 3-)
#   مفتاح = [بديل1, بديل2, ...]  الكود ياخد الأحسن
_EQ57_TAIL = ("\nFe + S -> FeS\nFeS + 2HCl -> FeCl2 + H2S"
              "\nH2S + Pb(CH3COO)2 -> 2CH3COOH + PbS")

MAIN_KEY = {
    "49": {"parts": [
        (6, "B: FeCl2\nC: H2S\nD: FeCl3\nE: Fe(OH)3\nF: Fe(OH)2\nG: CuS"),
        (3, "near:\nfeoh3 / E => reddish brown / red brown / brownish red / brown red / reddish / rust / rusty / brown\n"
            "cus / G => black\n"
            "feoh2 / F => greenish white / whitish green / green white / white green / pale green / "
            "light green / greenish / green")]},
    "50": {"parts": [
        (2, "A: CuS\nB: AgCl"),
        (1, "has: black")]},
    "51": {"parts": [
        (2, ["X: carbonate\nY: phosphate", "X: Na2CO3\nY: Na3PO4"]),     # الأيون أو الملح
        (3, "A: BaCO3\nB: Ba3(PO4)2\nC: AgCl")]},
    "53": {"parts": [
        (2, "near:\ndil / dilute / diluted => 3 / three\nconc / concentrated => 5 / five"),
        (4, "near:\nagcl / chloride => white\n"
            "agcl / chloride => dissolves / soluble / dissolved / dissolve / dissolving / quickly / readily / "
            "easily / rapidly / fast / completely / immediately\n"
            "agbr / bromide => yellow / yellowish / pale yellow / light yellow / cream / creamy / off white / whitish yellow\n"
            "agbr / bromide => slowly / partially / partly / sparingly / slightly / little / hardly")]},
    "56": {"parts": [
        (1, ["order: hy < h2x < hz < h2w",
             "orderl: y < x < z < w"]),                         # أو الطالب يرتب بالحروف بس
        (1, "numbers: 2, 3")]},
    "57": {"parts": [
        (2, "near:\nagcl / E => dissolves / soluble / dissolved / dissolve / dissolving / disappears\n"
            "feoh3 / D => insoluble / remains / remain / not dissolve / not soluble / undissolved / doesn / isn / "
            "unaffected / no change / stays"),
        (6, "A: FeCl2\nB: Fe(OH)2\nC: NH4Cl\nD: Fe(OH)3\nE: AgCl\nF: Fe2O3"),
        # الاختزال: CO (الأصلية) أو C أو H2 (كلها معادلات صح كيميائيًا)
        (4, ["eq:\nFe2O3 + 3CO -> 2Fe + 3CO2" + _EQ57_TAIL,
             "eq:\n2Fe2O3 + 3C -> 4Fe + 3CO2" + _EQ57_TAIL,
             "eq:\nFe2O3 + 3H2 -> 2Fe + 3H2O" + _EQ57_TAIL])]},
    "58": {"parts": [
        (3, ["X: bicarbonate\nY: sulphide\nZ: sulphite",
             "X: NaHCO3\nY: Na2S\nZ: Na2SO3"]),                 # الأيون أو الملح
        (2, "near:\nag2s / A => no change / unchanged / remains / remain / stays / stay / still / not change / doesn / "
            "no visible change / no color change / no colour change / unaffected / same color / same colour\n"
            "ag2so3 / B => white black / turns black / turn black / changes black / change black / "
            "becomes black / become black / blackens / converts black")]},
    "59": {"parts": [
        (2, "X: Br2\nY: I2"),
        (2, "near:\nbr2 / X => yellow\ni2 / Y => blue"),
        (2, ["near:\nagbr / Z => yellowish white / yellowish / pale yellow / light yellow / white yellow / "
             "whitish yellow / off white / cream / creamy\n"
             "agi / W => yellow",
             ("Z: AgBr\nW: AgI", HALF_CAP)]),             # الصيغ من غير ألوان = نص
        (2, ["has: irritating / irritant / irritates / irritation / pungent / suffocating / choking / acrid / "
             "sharp / strong smell / strong odor / strong odour / burning smell", "has: so2"]),   # الرائحة أو SO2
        (1, "has: green")]},
    # أي كبريتات ذايبة للأول (Na2SO4 / K2SO4 / H2SO4)، وأي كلوريد ذايب للتاني (NaCl / KCl / HCl)
    "60": "order: na2so4 / k2so4 / nh42so4 / h2so4 / sulphate ; nacl / kcl / hcl / chloride",
    "61": {"parts": [
        (3, "X: sulphide\nY: H2S\nZ: NaCl"),
        (1, "num: 33.333 ± 0.5"),
        (2, "A: PbS\nB: AgCl"),
        (2, "near:\npbs / A => black\nagcl / B => white"),
        (1, "has: violet / purple / grey / gray / lilac / dark"),
        (1, "has: soluble / dissolves / dissolved / dissolve ; nh4oh / nh3")]},
    "62": {"parts": [
        (4, "A: HCl\nB: HI\nC: HBr\nD: NO"),
        (4, ["X: NH3\nY: I2\nZ: SO2\nW: NO2", "X: NH4OH\nY: I2\nZ: SO2\nW: NO2"]),
        (1, "has: cr3 / green / reduces / reduced / reduction / unpaired / magnetic / paramagnetic"),
        (1, "has: blue"),
        (1, "has: haber / bosch")]},
    "64": {"parts": [
        (2, "Z: Ca(HCO3)2\nX: CO2"),
        (2, ["near:\ncaco3 / A => dissolves / soluble / dissolved / dissolve / dissolving / disappears / reacts / react\n"
             "caso4 / B => not dissolve / insoluble / undissolved / doesn / does not / isn / not soluble / not react / "
             "no reaction / unreactive / unchanged / remains",
             ("has: co2 / hcl / acid / hno3 / carbonated / carbonic", 0.5)]),             # الكاشف من غير الملاحظة = نص الجزء
        (2, "has: baso4 ; pbso4")]},
}


# ---- مفاتيح ناقصة في الامتحان الأساسي (كانت بتتقارن بإجابة الصفحة) ----
MAIN_KEY.update({
    # 52: anions of X,Y,Z,W + طريقة التفريق (الطريقتين مقبولتين)
    "52": {"parts": [
        (4, "X: iodide\nY: carbonate\nZ: sulphite\nW: chloride"),
        (1, ["has: violet / purple ; sunlight / light / sun",
             "has: co2 / carbon dioxide ; dissolve / dissolves / dissolved / soluble"])]},
    # 54: Ca(HCO3)2 + CO2 + معادلة H2SO4 + اللون أبيض
    "54": {"parts": [
        (2, "A: Ca(HCO3)2\nX: CO2"),
        (2, "eq:\nCa(HCO3)2 + H2SO4 -> CaSO4 + 2H2O"),
        (1, "has: white")]},
    # 55: qualitative/quantitative + A,B,Z (Na أو K أو NH4) + معادلة التسخين
    "55": {"parts": [
        (2, "X: quantitative\nY: qualitative"),
        (1, "order: qualitative < quantitative"),
        (3, ["A: Na2CO3\nB: NaHCO3\nZ: CO2",
             "A: K2CO3\nB: KHCO3\nZ: CO2",
             "A: (NH4)2CO3\nB: NH4HCO3\nZ: CO2"]),
        (2, ["eq:\n2NaHCO3 -> Na2CO3 + H2O + CO2",
             "eq:\n2KHCO3 -> K2CO3 + H2O + CO2"])]},
    # 63: A..E + AgI أصفر مش بيدوب في النشادر
    "63": {"parts": [
        (5, "A: I2\nB: Na2SO4\nC: SO2\nD: H2O\nE: Na2S2O3"),
        (2, "near:\nagi / iodide => yellow\n"
            "agi / iodide / ppt / precipitate => insoluble / remains / not dissolve / undissolved / doesn / does not dissolve")]},
})

# ---- قطع مشتركة بين مديلات البونص (كل قطعة ليها أكتر من شكل مقبول) ----
_RED   = ["eq:\nFe2O3 + 3CO -> 2Fe + 3CO2",
          "has: fe2o3 / hematite / ore ; co / carbon monoxide / coke ; reduction / reduce / reduced / reducing / blast"]
_HABER = ["eq:\nN2 + 3H2 -> 2NH3", "has: haber / bosch"]
_DISS  = ["has: dissolve / dissolving / dissolved / dissolves / dissolution ; h2o / nh4oh",
          "eq:\nNH3 + H2O -> NH4OH"]
_ACID  = ["eq:\nFe + H2SO4 -> FeSO4 + H2", "eq:\nFe + 2HCl -> FeCl2 + H2",
          "has: dilute / dil ; acid / hcl / h2so4"]
_BASE  = "has: naoh / nh4oh / nh3 / sodium hydroxide"
_CONC  = ["eq:\n3Fe + 8H2SO4 -> FeSO4 + Fe2(SO4)3 + 8H2O + 4SO2",
          "eq:\n2Fe + 6H2SO4 -> Fe2(SO4)3 + 3SO2 + 6H2O",
          "eq:\nFe + 2H2SO4 -> FeSO4 + SO2 + 2H2O",
          "has: concentrated / conc ; h2so4 ; so2"]
_SO3   = ["eq:\n2SO2 + O2 -> 2SO3",
          "has: so2 ; so3 ; oxidation / oxidized / oxidize / oxidizing / oxygen / o2 / air"]
_V2O5  = "has: v2o5 / vanadium"
_H2SO4 = ["eq:\nSO3 + H2O -> H2SO4",
          "has: so3 ; dissolve / dissolving / dissolved / dissolves / water / h2o ; h2so4"]
_CALC_X = "last: 0.2 ± 0.001"                      # (0.15x0.2 + 0.30x0.1) / 0.3 = 0.2 M
_CUSO4  = {"parts": [(1, "num: 2.495 ± 0.01"),     # كتلة CuSO4.5H2O
                     (1, "num: 0.635 ± 0.006")]}   # كتلة النحاس
_APP135 = "numset: 1, 3, 5"                         # اللي مبيأثرش في الوزن الظاهري
_APP24  = "numset: 2, 4"                            # اللي بيزوّد الوزن الظاهري

# ---- مديلات البونص: رقم السؤال في المديل -> مفتاح ----
BONUS_KEYS = {
    "bonus1": {"1": _CALC_X,
               "4": {"parts": [(1, _RED), (1, _HABER), (1, _DISS), (1, _ACID), (1, _BASE)]}},
    "bonus2": {"2": {"parts": [(1, _APP135), (1, _RED), (1, _HABER), (1, _DISS)]},
               "4": _CUSO4},
    "bonus3": {"1": {"parts": [(1, _APP135), (1, _RED), (1, _ACID), (1, _BASE)]},
               "2": _CALC_X},
    "bonus4": {"2": _CUSO4,
               "4": {"parts": [(1, _APP24), (1, _RED), (1, _CONC), (1, _SO3), (1, _V2O5), (1, _H2SO4)]}},
    # 5 و 6: الإجابة بتقبل نسخة "Or" (من غير خطوة الاختزال لأن الحديد معطى)
    "bonus5": {"2": _CALC_X,
               "4": [{"parts": [(1, _APP24), (1, _RED), (1, _HABER), (1, _DISS)]},
                     {"parts": [(1, _APP24), (1, _HABER), (1, _DISS)]}]},
    "bonus6": {"2": _CUSO4,
               "4": {"parts": [(1, _RED), (1, _HABER), (1, _DISS),
                               (1, _CONC), (1, _SO3), (1, _V2O5), (1, _H2SO4)]}},
}

# ======================================================================
#  نسخة معدّلة من المفاتيح (بتحل محل اللي فوق) بعد مراجعة إجابات طلبة حقيقية
# ======================================================================
_B64 = r"re: \b(?:[ab]\s*(?:and|&|,|،)\s*c|c\s*(?:and|&|,|،)\s*[ab])\b"     # A and C / C and B / B, C
_NOT_DISS = ("not dissolve / insoluble / undissolved / doesn / doesnot / does not / isn / not soluble / not react / "
             "no reaction / unreactive / unchanged / remains / dont")
MAIN_KEY.update({
    # 50: النواتج + اللون (أسماء بالصغير مقبولة، والحروف A and C / C and B مقبولة من غير كلمة black)
    "50": {"parts": [(2, "A: CuS\nB: AgCl"), (1, ["has: black", _B64])]},
    # 52: الأيونات (I لوحدها = 90%) + أي طريقة تفريق مقبولة (شمس / CO2 / حمض + غاز)
    "52": {"parts": [
        (2, ["X: iodide | iodine\nY: carbonate\nZ: sulphite\nW: chloride",
             ("X: ibare\nY: carbonate\nZ: sulphite\nW: chloride", 0.9)]),
        (2, ["has: violet / purple ; sunlight / light / sun",
             r"re: (?s)(?=.*(?:co2|carbon dioxide))(?=.*(?:dissol|solubl))",
             r"re: (?s)(?=.*(?:hcl|hno3|acid))(?=.*(?:co2|carbon dioxide|effervesc|bubbl|gas|fizz))",
             ("has: hcl / hno3 / acid / dilute", 0.3)])]},          # الكاشف من غير الملاحظة
    # 53: 3 و 5 (أو dil/conc) + ألوان بس تكفي
    "53": {"parts": [
        (2, ["near:\ndil / dilute / diluted => 3 / three\nconc / concentrated => 5 / five", "numbers: 3, 5"]),
        (4, ["near:\nagcl / chloride => white\n"
             "agcl / chloride => dissolves / soluble / dissolved / dissolve / dissolving / quickly / readily / "
             "easily / rapidly / fast / completely / immediately\n"
             "agbr / bromide => yellow / yellowish / pale yellow / light yellow / cream / creamy / off white / whitish yellow\n"
             "agbr / bromide => slowly / partially / partly / sparingly / slightly / little / hardly",
             "near:\nagcl / chloride => white\n"
             "agbr / bromide => yellow / yellowish / pale yellow / light yellow / cream / creamy / off white / whitish yellow"])]},
    # 55: X و Y ممكن يتبدلوا بين المديلات، والأيونات (CO3/HCO3) بتتقبل بدل الأملاح
    "55": {"parts": [
        (2, ["X: quantitative\nY: qualitative", "X: qualitative\nY: quantitative"]),
        (1, r"re: (?is)qualitat\w*.{0,40}quantit|\by\s*(?:then|before|first|->|→|<)|(?:then|first|before)\s*y\b"),   # ذكر الترتيب صراحة
        (4, ["A: Na2CO3\nB: NaHCO3\nZ: CO2", "A: K2CO3\nB: KHCO3\nZ: CO2",
             "A: (NH4)2CO3\nB: NH4HCO3\nZ: CO2", "A: carbonate\nB: bicarbonate\nZ: CO2"]),
        (1, ["eq:\n2NaHCO3 -> Na2CO3 + H2O + CO2", "eq:\n2KHCO3 -> K2CO3 + H2O + CO2"])]},
    # 59: الملاحظات (الألوان) هي الأساس، الصيغ مش شرط. الرائحة أو اللون الأخضر كفاية للغاز
    "59": {"parts": [
        (3, "near:\nbr2 / bromine / bromide / X => yellow / orange to yellow / orange into yellow / orange color into yellow / "
            "orange colour into yellow\ni2 / iodine / ibare / Y => blue / violet to blue / violet into blue / "
            "violet color into blue / violet colour into blue"),
        (3, ["near:\nagbr / Z => yellowish white / yellowish / pale yellow / light yellow / white yellow / "
             "whitish yellow / off white / cream / creamy\nagi / W => yellow",
             ("Z: AgBr\nW: AgI", 0.5)]),                                   # الصيغ من غير ألوان = نص
        (2, ["has: irritating / irritant / irritates / irritation / pungent / suffocating / choking / acrid / "
             "sharp / strong smell / strong odor / strong odour / burning smell ; green",
             "has: so2 ; green",
             ("has: green / dichromate / k2cr2o7", 0.9),                   # اللون الأخضر بس
             ("has: irritating / irritant / pungent / suffocating / choking / acrid / so2", 0.5)])]},
    # 60: أي كبريتات ذايبة + أي كلوريد ذايب (من غير ترتيب)
    "60": "has: na2so4 / k2so4 / nh42so4 / h2so4 / sulphate ; nacl / kcl / hcl / chloride",
    # 61: X و Y ممكن يتكتبوا مع بعض، والملح أو الأيون مقبول
    "61": {"parts": [
        (3, "X: sulphide | Na2S\nY: H2S | sulphide\nZ: NaCl | chloride"),
        (1, "num: 33.333 ± 0.5"),
        (2, "A: PbS\nB: AgCl"),
        (2, "near:\npbs / A => black\nagcl / B => white"),
        (1, "has: violet / purple / grey / gray / lilac / dark"),
        (1, "has: soluble / dissolves / dissolved / dissolve ; nh4oh / nh3")]},
    # 62: X = NH3 أو NH4، و Y = I2 أو I. جزء c بيتطلب بس لو إجابة الصفحة فيها c
    "62": [
        {"when": r"magnetic|haber|bosch|blue", "parts": [
            (5, "A: HCl\nB: HI\nC: HBr\nD: NO"),
            (5, "X: NH3 | NH4 | NH4OH\nY: I2 | ibare | iodine\nZ: SO2\nW: NO2"),
            (0.5, "has: cr3 / green / reduces / reduced / reduction / unpaired / magnetic / paramagnetic"),
            (0.5, "has: blue"),
            (2, ["has: haber / bosch", ("has: catalyst / iron / ammonia", 0.25)])]},
        {"unless": r"magnetic|haber|bosch|blue", "parts": [
            (4, "A: HCl\nB: HI\nC: HBr\nD: NO"),
            (4, "X: NH3 | NH4 | NH4OH\nY: I2 | ibare | iodine\nZ: SO2\nW: NO2")]}],
    # 64: جزء c (BaSO4 / PbSO4) بيتطلب بس لو إجابة الصفحة فيها c
    "64": [
        {"when": r"baso4|pbso4", "parts": [
            (2, "Z: Ca(HCO3)2\nX: CO2"),
            (2, ["near:\ncaco3 / A => dissolves / soluble / dissolved / dissolve / dissolving / disappears / reacts / react\n"
                 "caso4 / B => " + _NOT_DISS,
                 ("has: co2 / hcl / acid / hno3 / carbonated / carbonic", 0.5)]),
            (2, "has: baso4 ; pbso4")]},
        {"unless": r"baso4|pbso4", "parts": [
            (2, "Z: Ca(HCO3)2\nX: CO2"),
            (2, ["near:\ncaco3 / A => dissolves / soluble / dissolved / dissolve / dissolving / disappears / reacts / react\n"
                 "caso4 / B => " + _NOT_DISS,
                 ("has: co2 / hcl / acid / hno3 / carbonated / carbonic", 0.5)])]}],
})

_EQ57_CORE = "\nFe + S -> FeS\nFeS + 2HCl -> FeCl2 + H2S"      # سطر خلات الرصاص مش مطلوب (الطالب مش مسؤول عنه)
MAIN_KEY["57"] = {"parts": [
    (2, "near:\nagcl / E => dissolves / soluble / dissolved / dissolve / dissolving / disappears\n"
        "feoh3 / D => insoluble / remains / remain / not dissolve / not soluble / undissolved / doesn / isn / "
        "unaffected / no change / stays"),
    (6, "A: FeCl2\nB: Fe(OH)2\nC: NH4Cl\nD: Fe(OH)3\nE: AgCl\nF: Fe2O3"),
    (4, ["eq:\nFe2O3 + 3CO -> 2Fe + 3CO2" + _EQ57_CORE,
         "eq:\n2Fe2O3 + 3C -> 4Fe + 3CO2" + _EQ57_CORE,
         "eq:\nFe2O3 + 3H2 -> 2Fe + 3H2O" + _EQ57_CORE])]}

# ---- دمج كل المديلات في مفتاح واحد: كل رقم سؤال = كل الإجابات المحتملة له في كل المديلات ----
# الكود بيقارن إجابة الطالب بكل واحدة وياخد الأعلى، فمش محتاج تعرف الطالب في أنهي مديل.
ANSWER_KEY = {}
for _src in [MAIN_KEY] + list(BONUS_KEYS.values()):
    for _num, _k in _src.items():
        ANSWER_KEY.setdefault(_num, []).extend(_k if isinstance(_k, list) else [_k])

# False: الكود بيحط الدرجة في الخانة بس (وأنت بتدوس Save).
# True : كمان بيدوس "Approve and go to next" على كل سؤال عشان يتحسب "اتصحح".
APPROVE_AFTER_SET = False

# بعد ما الكود يحط الدرجات: أول ما تدوس Save في المتصفح بينتقل للطالب اللي بعده لوحده.
# (لسه تقدر تدوس في الـ CMD: Enter = كمّل | s = اتخطى | q = وقف وكمّل للمقارنة)
SAVE_WAIT = 2.0      # ثواني يستنى بعد الضغط على Save عشان الطلب يخلص قبل ما يفتح الطالب اللي بعده

# True = الكود نفسه يدوس Save ويروح للطالب اللي بعده (بعد ما يحط الدرجات). False = انت اللي بتدوس Save.
AUTO_SAVE = True
AUTO_SAVE_DELAY = 5.0   # ثواني تراجع فيها الدرجات قبل ما الكود يدوس Save (0 = فورًا)
SAVE_VERIFY_TIMEOUT = 8.0   # أقصى وقت يستنى فيه السيرفر يرد على Save قبل ما يقول إنه مش اتحفظ
SAVE_DEBUG = True           # يطبع الطلب اللي اتبعت للسيرفر (للتأكد إن الدرجات فعلًا اتبعتت). خليه False بعد ما تتأكد
# ==================================================

# ---- selectors صفحة القائمة ----
NEXT_SELECTOR = "li.paginate_button.next:not(.disabled) a"
LENGTH_SELECT = "select[name='default-datatable_length']"

start_dt = datetime.strptime(START_TIME, TIME_FORMAT)
end_dt = datetime.strptime(END_TIME, TIME_FORMAT)

# ---- قراءة صفحة الإجابات: الأسئلة المقالية اللي محتاجة تصحيح بس ----
JS_READ_CARDS = """
const cards = document.querySelectorAll(
  'article[data-grading-card][data-question-type="essay"][data-state="pending"]');
return Array.from(cards).map(c => {
  const num = (c.querySelector('.exercise-grading__question-number strong') || {}).textContent || '';
  const ans = c.querySelector('.exercise-grading__student-text');
  const hasImg = !!c.querySelector('.exercise-grading__answer img');
  let correct = '';
  c.querySelectorAll('.exercise-grading__reference-item').forEach(it => {
    const lab = it.querySelector('.exercise-grading__section-label');
    if (lab && lab.textContent.trim() === 'Correct answer') {
      const rt = it.querySelector('.exercise-grading__rich-text');
      correct = rt ? rt.textContent : '';
    }
  });
  const inp = c.querySelector('input[data-grade-input]');
  return {
    id: c.getAttribute('data-answer-id'),
    num: num.trim(),
    student: ans ? ans.textContent.trim() : '',
    hasImg: hasImg,
    correct: correct.trim(),
    max: inp ? parseFloat(inp.getAttribute('max') || '1') : null,
    hasInput: !!inp
  };
});
"""

JS_SET_GRADE = """
const c = document.querySelector('article[data-answer-id="' + arguments[0] + '"]');
if (!c) return false;
const inp = c.querySelector('input[data-grade-input]');
if (!inp) return false;
c.scrollIntoView({block: 'center'});
inp.value = arguments[1];
inp.dispatchEvent(new Event('input', {bubbles: true}));
inp.dispatchEvent(new Event('change', {bubbles: true}));
return true;
"""

JS_GET_GRADE = """
const c = document.querySelector('article[data-answer-id="' + arguments[0] + '"]');
const inp = c ? c.querySelector('input[data-grade-input]') : null;
return inp ? inp.value : null;
"""

JS_APPROVE = """
const c = document.querySelector('article[data-answer-id="' + arguments[0] + '"]');
const b = c ? c.querySelector('[data-approve-answer]') : null;
if (b) { b.click(); return true; }
return false;
"""

STOP_WORDS = {"is", "are", "the", "a", "an", "as", "of", "and", "it", "to", "in",
              "when", "added", "add", "adding", "gives", "give", "will", "be", "with",
              "by", "for", "from", "then", "this", "that", "its"}
SYNONYMS = {"ppt": "precipitate", "colour": "color", "sulfide": "sulphide",
            "sulfate": "sulphate", "dil": "dilute", "conc": "concentrated",
            "heat": "heating", "heated": "heating",
            # رموز الأيونات -> أسماء
            "ag": "silver", "pb": "lead", "pb2": "lead", "cu": "copper", "cu2": "copper",
            "ca": "calcium", "ca2": "calcium", "cl": "chloride",
            "fe": "iron", "fe3": "iron iii", "fe2": "iron ii",
            "br": "bromide", "bromine": "br2", "iodine": "i2", "sulfite": "sulphite",
            "sulphur": "s", "sulfur": "s", "water": "h2o"}
PHRASES = [
           # ---- كواشف تانية مقبولة (Q60) و Cr(III) ----
           (r"potassium\s+sul[fp]h?ate", "k2so4"), (r"ammonium\s+sul[fp]h?ate", "nh42so4"),
           (r"potassium\s+chloride", "kcl"),
           (r"\bcr\s*\(?\s*\+?\s*(?:3|iii)\s*\+?\s*\)?(?![a-z0-9])", "cr3"),          # Cr3+ / Cr+3 / Cr(III)
           (r"sodium\s+thiosul[fp]h?ate", "na2s2o3"),
           (r"\bwater\b", "h2o"),
           # ---- أملاح الصوديوم/البوتاسيوم/الأمونيوم + أيون اليوديد + الثيوكبريتات ----
           (r"sodium\s+(?:bi|hydrogen\s*)carbonate", "nahco3"),
           (r"potassium\s+(?:bi|hydrogen\s*)carbonate", "khco3"),
           (r"ammonium\s+(?:bi|hydrogen\s*)carbonate", "nh4hco3"),
           (r"sodium\s+carbonate", "na2co3"), (r"potassium\s+carbonate", "k2co3"),
           (r"sodium\s+thio?sul[fp]h?ate", "na2s2o3"),
           (r"iod(?:ine|ide)\s+ion", "iodide"),                                  # iodine ion = iodide
           (r"(?<![a-z0-9])i\s*\^?\s*(?:[-−–]\s*1?|1\s*[-−–])(?![a-z0-9])", "iodide"),   # I- / I⁻ / I -1
           # ---- أخطاء كتابة بتتكرر عند الطلبة ----
           (r"\bc[il]nh4\b", "nh4cl"), (r"\bo3fe2\b", "fe2o3"),                  # ClNH4 / O3Fe2 (مقلوبة)
           (r"\bnac1\b", "nacl"), (r"\bna\s*,\s*so4", "na2so4"),                # NaC1 / Na,SO4
           (r"\bba3?\s*\(?\s*po4\s*\)?\s*2?(?![a-z0-9])", "ba3po42"),          # BaPO4 = Ba3(PO4)2
           (r"\bcahco3(?![a-z0-9])", "cahco32"),                                  # Ca(HCO)3 / CaHCO3
           # ---- أسماء المواد -> صيغها (الطالب ممكن يكتب الاسم أو الصيغة) ----
           (r"calcium\s+(?:bi|hydrogen\s*)carbonate", "cahco32"),
           (r"hydrogen\s*carbonate|bicarbonate", "bicarbonate"),
           (r"silver\s+chloride", "agcl"), (r"silver\s+bromide", "agbr"), (r"silver\s+iodide", "agi"),
           (r"silver\s+sul[fp]h?ide", "ag2s"), (r"silver\s+sul[fp]h?ite", "ag2so3"),
           (r"copper\s*(?:\(?\s*ii\s*\)?)?\s*sul[fp]h?ide", "cus"),
           (r"lead\s*(?:\(?\s*ii\s*\)?)?\s*sul[fp]h?ide", "pbs"),
           (r"lead\s*(?:\(?\s*ii\s*\)?)?\s*sul[fp]h?ate", "pbso4"),
           (r"barium\s+sul[fp]h?ate", "baso4"), (r"calcium\s+sul[fp]h?ate", "caso4"),
           (r"barium\s+carbonate", "baco3"), (r"barium\s+phosphate", "ba3po42"),
           (r"(?:iron\s*\(?\s*ii\s*\)?|ferrous)\s+chloride", "fecl2"),
           (r"(?:iron\s*\(?\s*iii\s*\)?|ferric)\s+chloride", "fecl3"),
           (r"(?:iron\s*\(?\s*iii\s*\)?|ferric)\s+hydroxide", "feoh3"),
           (r"(?:iron\s*\(?\s*ii\s*\)?|ferrous)\s+hydroxide", "feoh2"),
           (r"(?:iron\s*\(?\s*iii\s*\)?|ferric)\s+oxide", "fe2o3"),
           (r"ammonium\s+chloride", "nh4cl"),
           (r"hydrogen\s+sul[fp]h?ide", "h2s"), (r"sul[fp]h?ur\s+dioxide", "so2"),
           (r"carbon\s+dioxide", "co2"),
           (r"hydrogen\s+chloride", "hcl"), (r"hydrogen\s+bromide", "hbr"),
           (r"hydrogen\s+iodide", "hi"),
           (r"nitric\s+oxide|nitrogen\s+monoxide", "no"), (r"nitrogen\s+dioxide", "no2"),
           (r"sodium\s+sul[fp]h?ate", "na2so4"),
           # ---- شحنات الأيونات: CO3²⁻ / S²⁻ / PO4³⁻ ... ----
           (r"\bs\s*\^?\s*(?:2\s*[-−–]|[-−–]\s*2)(?![a-z0-9])", "sulphide"),
           (r"\bhco3\s*[-−–]?(?![a-z0-9])", "bicarbonate"),
           (r"\bco3(?:\s*\^?\s*(?:2\s*[-−–]|[-−–]\s*2))?(?![a-z0-9])", "carbonate"),
           (r"\bpo4(?:\s*\^?\s*(?:3\s*[-−–]|[-−–]\s*3))?(?![a-z0-9])", "phosphate"),
           (r"\bso3(?:\s*\^?\s*(?:2\s*[-−–]|[-−–]\s*2))?(?![a-z0-9])", "sulphite"),
           # ---- القديم ----
           (r"amm?on(?:ium|ia)\s+carbonate?|\(\s*nh4\s*\)\s*2\s*co3", "nh42co3"),   # ammonium / ammonia / amonia carbonate
           (r"\bsolution\s+([a-z])(?![a-z0-9])", r"solution\1"),                # Solution A -> solutiona
           (r"\bfe\s*\(?\s*\+?\s*(?:3|iii)\s*\+?\s*\)?(?![a-z0-9])", "iron iii"),   # Fe+3 / Fe3+ / Fe(III)
           (r"\bfe\s*\(?\s*\+?\s*(?:2|ii)\s*\+?\s*\)?(?![a-z0-9])", "iron ii"),
           (r"thermal decomposition|thermally decompos\w*", "heating"),
           (r"ammonium hydroxide|ammonia solution|aqueous ammonia", "nh4oh"),
           (r"\bammonia\b", "nh3"),
           (r"hydrochloric acid", "hcl"),
           (r"sulphuric acid|sulfuric acid", "h2so4"),
           (r"aluminum nitrate|aluminium nitrate|al\s*\(\s*no3\s*\)\s*3", "alno33"),
           (r"ferrous sul[fp]h?ate|iron\s*\(?\s*ii\s*\)?\s*sul[fp]h?ate", "feso4"),
           (r"calcium carbonate", "caco3"),
           (r"calcium bromide", "cabr2"),
           (r"ammonium bromide", "nh4br"),
           (r"sodium\s+chloride", "nacl")]


def tokens(text, keep_letters=False):
    """كلمات الإجابة بعد التوحيد: حروف صغيرة، FeCl³ -> fecl3، Fe(OH)3 -> feoh3،
    من غير ترقيم السطر ولا كلمات الربط ولا حروف التسمية الوحيدة (X, A, B)."""
    t = unicodedata.normalize("NFKC", text or "")
    t = re.sub(r"\b([A-Z])(?=[A-Z][a-z]{4,})", r"\1 ", t)           # XQuantitative -> X Quantitative
    t = re.sub(r"(?<![\w'])I(?![\w'])(?!\s*\^?\s*\d?\s*[-−–+])", " ibare ", t)   # I لوحدها (مش I- ولا I2)
    t = re.sub(r"(?<![\w'])S(?![\w'])(?!\s*\^?\s*\d?\s*[-−–+])", " sulphide ", t)  # S لوحدها = sulphide
    t = re.sub(r"\b(is|are|of|to)(?=[A-Z])", r"\1 ", t).lower()   # isPbs -> is pbs
    t = re.sub(r"\((aq|s|g|l)\)", " ", t)                      # (aq) (s) (g) (l)
    t = re.sub(r"\(([a-z0-9]+)\)(?=\d)", r"\1", t)             # Fe(OH)3 -> feoh3 ، (NH4)2CO3 -> nh42co3
    t = re.sub(r"^\s*\d+\s*[\)\.\-:]\s*", "", t, flags=re.M)    # ترقيم السطر "11)"
    for pat, rep in PHRASES:
        t = re.sub(pat, rep, t)
    out = []
    for w0 in re.findall(r"\w+", t):
        for w in SYNONYMS.get(w0, w0).split():
            if w in STOP_WORDS or (len(w) == 1 and w.isalpha() and not keep_letters):
                continue
            out.append(w)
    merged, i = [], 0                                    # Ca(HCO3) = calcium bicarbonate = Ca(HCO3)2
    while i < len(out):
        if out[i] == "calcium" and i + 1 < len(out) and out[i + 1] == "bicarbonate":
            merged.append("cahco32"); i += 2
        else:
            merged.append(out[i]); i += 1
    return merged


def _strip_coef(x):
    y = re.sub(r"^\d+(?=[a-z])", "", x)
    return SYNONYMS.get(y, y)


def _tok_match(w, s_set):
    """1.0 لو الكلمة موجودة، أو صيغة بنفس الحروف بترتيب تاني (3KNO = KNO3)،
    أو غلطة إملائية بسيطة في كلمة (Potasium). الصيغ المختلفة (FeCl2 / FeCl3) مش بتتقبل."""
    if w in s_set:
        return 1.0
    ws = _strip_coef(w)                                   # 3CO2 = CO2 ، 2Fe = Fe
    if any(_strip_coef(x) == ws for x in s_set):
        return 1.0
    if any(ch.isdigit() for ch in w):
        return 1.0 if any(sorted(x) == sorted(w) for x in s_set) else 0.0
    if len(w) >= 5 and any(len(x) >= 5 and abs(len(x) - len(w)) <= (2 if len(w) >= 9 else 1) and not any(c.isdigit() for c in x)
                           and SequenceMatcher(None, w, x).ratio() >= 0.9 for x in s_set):
        return 1.0
    return 0.0


def _match(l_tok, s_set):
    return sum(_tok_match(w, s_set) for w in l_tok) / len(l_tok)


def _variants(line):
    """السطر زي ما هو، أو من غير القوس، أو محتوى القوس بس:
    'Potassium iodide (KI)' تتقبل 'potassium iodide' أو 'KI'."""
    vs = [line]
    paren = re.findall(r"\s\(([^()]+)\)", line)
    if paren:
        vs.append(re.sub(r"\s\([^()]+\)", " ", line))
        vs.extend(paren)
    return [tokens(v) for v in vs if tokens(v)]


LABEL_LINE = re.compile(r"^\s*\(?([A-Za-z])\)?\s*[:=]\s*(.*)$")


def _labeled_key(correct):
    pairs = []
    for ln in (correct or "").split("\n"):
        if not ln.strip():
            continue
        m = LABEL_LINE.match(ln)
        vs = [tokens(x) for x in m.group(2).split("|") if tokens(x)] if m else []
        if not vs:
            return None
        pairs.append((m.group(1).lower(), vs))        # كل حرف ليه بديل أو أكتر: "Y: H2S | sulphide"
    return pairs or None


def _segments(text, loose=None):
    """يقسم إجابة الطالب على حروف التسمية: {a: كلمات A, b: كلمات B ...}.
    loose = حروف التسمية اللي في الإجابة الصحيحة، بتتقبل حتى لو صغيرة (a ag, b pb)."""
    t = unicodedata.normalize("NFKC", text or "")
    t = re.sub(r"\b([A-Z])(?=[A-Z][a-z]{4,})", r"\1 ", t)           # XQuantitative -> X Quantitative
    marks = []
    not_label = {"white", "black", "yellow", "green", "blue", "brown", "red", "colorless", "colourless",
                 "solid", "gas", "precipitate", "ppt", "salt", "compound", "reaction", "solution",
                 "mixture", "pale", "light", "dark"}
    for m in re.finditer(r"(?<!\w)(\(?)([A-Za-z])(\)?)(?!\w)", t):
        letter = m.group(2)
        line_start = not t[t.rfind("\n", 0, m.start()) + 1:m.start()].strip()
        nxt = re.match(r"[\s.:=)\-]*([A-Za-z]+)", t[m.end():])
        if (letter.islower() and letter in "abcdefwxyz" and line_start and nxt
                and nxt.group(1).lower() not in not_label):
            marks.append((m.start(), m.end(), letter))             # b Cus / a AgCl في أول السطر
            continue
        after = t[m.end():m.end() + 3].lstrip()
        if letter in "IS" and after[:1] not in (":", "="):
            continue                                   # I و S = أيونات (I- / S-2 / I / S) مش حروف تسمية
        if (letter.isupper() or m.group(1) or after[:1] in (":", "=", ")")
                or (loose and letter.lower() in loose)):
            marks.append((m.start(), m.end(), letter.lower()))
    seg, pieces = {}, []
    for i, (st, en, lab) in enumerate(marks):
        nxt = marks[i + 1][0] if i + 1 < len(marks) else len(t)
        seg.setdefault(lab, []).extend(tokens(t[en:nxt]))
        pieces.append((lab, t[en:nxt]))
    for i in range(len(pieces) - 1):                   # "anion of X and Y is S": X و Y ليهم نفس الإجابة
        lab, raw = pieces[i]
        if re.fullmatch(r"[\s,&،]*(?:and|و)?[\s,&،]*", raw, flags=re.I):
            seg[lab] = seg.get(lab, []) + tokens(pieces[i + 1][1])
    return seg


def _fix_reversed(text):
    """FeCl2:A  ->  A: FeCl2  (الطالب كتب الصيغة قبل الحرف)."""
    lines = (text or "").split("\n")
    rev = [re.match(r"^\s*(.+?)\s*[:=]\s*\(?([A-Ga-g])\)?\s*$", ln) for ln in lines]
    fwd = [re.match(r"^\s*\(?([A-Za-z])\)?\s*[:=)]", ln) for ln in lines]
    if sum(bool(r) for r in rev) >= 3 and sum(bool(r) for r in rev) > sum(bool(f) for f in fwd):
        lines = [("%s: %s" % (m.group(2).upper(), m.group(1))) if m else ln for m, ln in zip(rev, lines)]
    return "\n".join(lines)


def _mv(vs, s_set):
    return max(_match(v, s_set) for v in vs)


def _score_labeled(student, pairs):
    student = _fix_reversed(student)
    s_all = set(tokens(student))
    if not s_all:
        return 0.0
    seg = _segments(student)
    keys = {lab for lab, _ in pairs}
    if sum(lab in seg for lab in keys) < min(2, len(keys)):
        loose = _segments(student, loose=keys)        # جرّب الحروف الصغيرة (a ag, b pb, c cu)
        if sum(lab in loose for lab in keys) >= min(2, len(keys)):
            seg = loose
    empty = [lab for lab in keys if not seg.get(lab)]
    if empty and any(lab in seg for lab in keys):     # حرف فاضي: جرّب الحروف الصغيرة (a is CO3)
        loose = _segments(student, loose=keys)
        for lab in empty:
            if loose.get(lab):
                seg[lab] = loose[lab]
    has_labels = any(lab in seg for lab, _ in pairs)
    fs = []
    for lab, vs in pairs:
        anywhere = _mv(vs, s_all)
        if not has_labels:
            fs.append(anywhere)                       # الطالب كتب من غير A/B
        elif lab in seg:
            f = _mv(vs, set(seg[lab]))
            if f < anywhere:                          # القيمة موجودة بس في مكان تاني (متبدلة)
                f = max(f, min(anywhere, SWAP_CREDIT))
            fs.append(f)
        else:
            fs.append(min(anywhere, UNLABELED_CREDIT))     # القيمة موجودة بس من غير حرفها
    return sum(fs) / len(fs)


def _letters(text, loose=False):
    """الحروف اللي الطالب كتبها (A, C ...) من غير حرف I.
    loose=True: أي حرف لوحده بيتقبل سواء a أو A (بنستخدمها لسؤال الحروف)."""
    t = unicodedata.normalize("NFKC", text or "")
    found = set()
    for m in re.finditer(r"(?<!\w)(\(?)([A-Za-z])(\)?)(?!\w)", t):
        letter = m.group(2)
        after = t[m.end():m.end() + 6].lower().lstrip()
        before = t[max(0, m.start() - 6):m.start()].lower().rstrip()
        if (loose or letter.isupper() or m.group(1) or m.group(3)
                or after.startswith(("and", ",", "&")) or before.endswith(("and", ",", "&"))):
            found.add(letter.upper())
    found.discard("I")
    return found


WINDOW = 8            # أقصى مسافة (كلمات) بين الحاجة واللي المفروض تكون جنبها
UNATTRIBUTED = 0.8    # الطالب كتب الإجابة من غير ما يربطها بالحرف/الصيغة
NEG_WORDS = {"not", "no", "doesn", "don", "isn", "never", "cannot", "neither", "nor"}
SWAP_CREDIT = 0.25    # القيمة صح بس تحت حرف غلط (A و B متبدلين)
UNLABELED_CREDIT = 0.5   # القيمة صح بس من غير حرفها (Z مش مذكور): نص الدرجة للعنصر ده


def _labelize(text):
    """الحرف الكبير لوحده (E أو (E)) بيتحول لكلمة labele عشان نقدر نربط بيه."""
    t = unicodedata.normalize("NFKC", text or "")
    kw = r"ppt|precipitate|vapou?rs?|gas|comp|compound|salt|substance|anion|cation|solution|sol|element"
    t = re.sub(r"\b(%s)\s+\(?([b-hj-z])\)?(?![\w])" % kw,                      # ppt z / vapor x
               lambda m: "%s label%s " % (m.group(1), m.group(2)), t, flags=re.I)
    t = re.sub(r"(?<![\w'])\(?([b-hj-z])\)?(?=\s*(?:is\b|are\b|:|=|-|–))",       # z is ... / y: ... / x-yellow
               lambda m: " label%s " % m.group(1), t)
    return re.sub(r"(?<![\w])\(?([A-HJ-RT-Z])\)?(?![\w])", lambda m: " label%s " % m.group(1).lower(), t)


def _stream(text, label=False, keep=False):
    return tokens(_labelize(text) if label else text, keep_letters=keep)


def _find_alt(stream, alt):
    n = len(alt)
    return [i for i in range(len(stream) - n + 1)
            if all(_tok_match(alt[k], {stream[i + k]}) >= 1.0 for k in range(n))] if n else []


def _alts(spec, label=False, keep=False):
    return [a for a in (_stream(x.strip(), label, keep) for x in spec.split("/")) if a]


def _score_has(student, spec):
    """has: أ / ب ; ج / د   ->  لازم (أ أو ب) و (ج أو د). النتيجة نسبة المجموعات اللي اتحققت."""
    stream = _stream(student)
    groups = [g for g in spec.split(";") if g.strip()]
    ok = sum(1 for g in groups if any(_find_alt(stream, a) for a in _alts(g)))
    return ok / len(groups) if groups else 0.0


def _score_near(student, spec):
    """near: الصيغة / الحرف => اللون أو النتيجة. كل لون بيتنسب لأقرب مادة قبله،
    فلو الطالب بدّل الألوان بين المواد السطر بياخد صفر."""
    stream = _stream(student, label=True)
    rows = []                                       # (مفتاح المادة, مواضعها, مواضع النتيجة)
    for line in spec.split("\n"):
        if "=>" not in line:
            continue
        left, right = line.split("=>", 1)
        lk = re.sub(r"\s+", " ", left.strip().lower())
        L = [i for a in _alts(left, True) for i in _find_alt(stream, a)]
        R = []
        for a in _alts(right, True):
            neg_alt = any(w in NEG_WORDS for w in a)
            for i in _find_alt(stream, a):
                if not neg_alt and any(w in NEG_WORDS for w in stream[max(0, i - 2):i]):
                    continue                          # "does not dissolve" مش "dissolves"
                R.append(i)
        rows.append((lk, L, R))
    subj = [(i, lk) for lk, L, _ in rows for i in L]

    def owner(r):
        before = [(i, lk) for i, lk in subj if i <= r]
        if before:
            i, lk = max(before, key=lambda x: x[0])
            if r - i <= 7:
                return lk
        near = [(abs(i - r), lk) for i, lk in subj if abs(i - r) <= WINDOW]
        return min(near)[1] if near else None

    def score_with(owner_fn):
        scores = []
        for lk, L, R in rows:
            if any(owner_fn(r) == lk for r in R):
                scores.append(1.0)
            elif not L and any(owner_fn(r) is None for r in R):
                scores.append(UNATTRIBUTED)        # كتب النتيجة من غير ما يذكر المادة
            else:
                scores.append(0.0)
        return sum(scores) / len(scores) if scores else 0.0

    best = score_with(owner)
    if not subj and rows:                              # من غير ما يذكر المواد: الترتيب نفسه كفاية
        prev, ok = -1, True
        for _, _, R in rows:
            nxt = [r for r in sorted(R) if r > prev]
            if not nxt:
                ok = False
                break
            prev = nxt[0]
        if ok:
            best = max(best, 1.0)

    # الطالب كتب النتيجة قبل المادة (3 for dil and 5 for conc): النتيجة بتتنسب لأقرب مادة بعدها
    if subj:
        first_subj = min(i for i, _ in subj)
        adj = [r for _, _, R in rows for r in R if any(abs(r - i) <= 3 for i, _ in subj)]
        if adj and min(adj) < first_subj:
            def owner_after(r):
                after = [(i, lk) for i, lk in subj if i > r]
                if after:
                    i, lk = min(after, key=lambda x: x[0])
                    if i - r <= 6:
                        return lk
                return owner(r)
            best = max(best, score_with(owner_after))
    return best


def _score_order(student, spec, keep=False):
    """order: أ < ب < ج  ->  الترتيب. الترتيب الغلط = نص (ولو كتب > بالعكس بيتقبل)."""
    items = [x.strip() for x in re.split(r"[<;]", spec) if x.strip()]
    stream = _stream(student, keep=keep)
    pos = []
    for it in items:
        hits = [i for a in _alts(it, keep=keep) for i in _find_alt(stream, a)]
        pos.append(min(hits) if hits else None)
    present = [p for p in pos if p is not None]
    if not present:
        return 0.0
    frac = len(present) / len(items)
    pairs = [(a, b) for a in range(len(present)) for b in range(a + 1, len(present))]
    if not pairs:
        return frac
    asc = sum(1 for a, b in pairs if present[a] < present[b])
    rev_ok = ">" in (student or "")
    if asc == len(pairs) or (asc == 0 and rev_ok):
        return frac
    ratio = max(asc, (len(pairs) - asc) if rev_ok else 0) / len(pairs)
    return frac * min(max(ratio, 0.5), 0.8)            # ترتيب غلط: نص على الأكتر


_NUMWORDS = {"one": 1, "two": 2, "three": 3, "four": 4, "five": 5,
             "first": 1, "second": 2, "third": 3, "fourth": 4, "fifth": 5}


def _score_numbers(student, spec):
    """numbers: 2, 3  ->  أرقام لوحدها (Equation 2 and 3 / second and third)."""
    want = {int(x) for x in re.findall(r"\d+", spec)}
    t = unicodedata.normalize("NFKC", student or "").lower()
    got = {int(x) for x in re.findall(r"(?<![\w.])([1-9])(?![\w.])", t)}
    got |= {int(x) for x in re.findall(r"(?<![\w.])([1-9])(?:st|nd|rd|th)\b", t)}
    got |= {v for w, v in _NUMWORDS.items() if re.search(r"\b%s\b" % w, t)}
    return len(want & got) / len(want | got) if got else 0.0


def _score_num(student, spec):
    """num: 33.333 ± 0.5  ->  رقم قريب من القيمة (أي رقم في الإجابة)."""
    m = re.match(r"\s*([\d.]+)\s*(?:±|\+-|\|)\s*([\d.]+)", spec)
    target, tol = float(m.group(1)), float(m.group(2))
    t = unicodedata.normalize("NFKC", student or "")
    nums = [float(x) for x in re.findall(r"\d+(?:\.\d+)?", t.replace(",", ""))]
    if re.search(r"\b1\s*/\s*3\b", t):
        nums.append(100 / 3)
    nums += [n * 100 for n in nums if 0 < n < 1]          # 0.333 = 33.3%
    return 1.0 if any(abs(n - target) <= tol for n in nums) else 0.0


def _score_eq(student, spec):
    """eq: معادلات. كل معادلة بتتقارن بأحسن مقطع في إجابة الطالب (معامل الصيغة مش مهم)."""
    stream = _stream(student, keep=True)
    scores = []
    for line in spec.split("\n"):
        kt = tokens(line, keep_letters=True)
        if not kt:
            continue
        w = len(kt) + 3
        best = 0.0
        for i in range(max(1, len(stream) - w + 1)):
            win = set(stream[i:i + w])
            sc = sum(_tok_match(x, win) for x in kt) / len(kt)
            if not _tok_match(kt[0], win):
                sc *= 0.5                         # المتفاعل الأول ناقص = المعادلة غلط
            best = max(best, sc)
        scores.append(best)
    return sum(scores) / len(scores) if scores else 0.0


def _score_parts(student, parts):
    """سؤال متقسم أجزاء: [(وزن, مفتاح), ...]. المفتاح ممكن يكون قائمة بدائل."""
    tot = sum(w for w, _ in parts)
    sc = 0.0
    for w, k in parts:
        ks = k if isinstance(k, list) else [k]
        sc += w * max(min(score_answer(student, x[0] if isinstance(x, tuple) else x),
                          x[1] if isinstance(x, tuple) else 1.0) for x in ks)
    return sc / tot if tot else 0.0


def _score_last(student, spec):
    """last: 0.2 ± 0.001 -> الناتج النهائي: آخر رقم، أو أول رقم بعد آخر علامة =
    (عشان رقم زي 0.2 لتر في الحل ما يتحسبش إجابة)."""
    m = re.match(r"\s*([\d.]+)\s*(?:±|\+-|\|)\s*([\d.]+)", spec)
    target, tol = float(m.group(1)), float(m.group(2))
    t = unicodedata.normalize("NFKC", student or "")
    t = re.sub(r"(?<=\d),(?=\d)", ".", t)
    nums = re.findall(r"\d+(?:\.\d+)?", t)
    if not nums:
        return 0.0
    cand = [float(nums[-1])]
    if "=" in t:
        tail = re.findall(r"\d+(?:\.\d+)?", t.rsplit("=", 1)[1])
        if tail:
            cand.append(float(tail[0]))
    elif len(nums) <= 3:
        cand += [float(x) for x in nums]
    return 1.0 if any(abs(c - target) <= tol for c in cand) else 0.0


_NUM_RUN = re.compile(r"(?<!\w)[1-9](?:\s*(?:[,،;&]|and|و)\s*[1-9])+(?!\w)(?!\.\d)")


def _score_numset(student, spec):
    """numset: 1, 3, 5 -> قائمة أرقام (1, 3 & 5). بتتجاهل ترقيم الخطوات (1- 2- 3-).
    لو مفيش قائمة بفواصل بنرجع لـ numbers."""
    want = {int(x) for x in re.findall(r"\d+", spec)}
    t = unicodedata.normalize("NFKC", student or "")
    best = 0.0
    for m in _NUM_RUN.finditer(t):
        got = {int(x) for x in re.findall(r"\d", m.group(0))}
        best = max(best, len(want & got) / len(want | got))
    return best if best else _score_numbers(student, spec)


def _score_re(student, spec):
    """re: regex -> 1 لو الإجابة فيها النمط ده (للحروف زي A and C)."""
    return 1.0 if re.search(spec.strip(), unicodedata.normalize("NFKC", student or ""), re.I) else 0.0


PREFIX_SCORERS = (("re:", _score_re), ("has:", _score_has), ("near:", _score_near), ("order:", _score_order),
                  ("orderl:", lambda st, sp: _score_order(st, sp, keep=True)),
                  ("numbers:", _score_numbers), ("numset:", _score_numset), ("last:", _score_last),
                  ("num:", _score_num), ("eq:", _score_eq))


def _alt_text(a):
    if isinstance(a, tuple):
        return a[0]
    if isinstance(a, dict):
        return " | ".join((k[0] if isinstance(k, list) else k).replace("\n", " ⏎ ") for _, k in a["parts"])
    return a


def score_answer(student, correct):
    """نسبة (0..1) من إجابة الطالب الصح."""
    low = (correct or "").lstrip().lower()
    for prefix, fn in PREFIX_SCORERS:
        if low.startswith(prefix):
            return fn(student, correct.split(":", 1)[1])
    if (correct or "").lower().startswith("identify:"):
        # "A is NaCl" / "A: NaCl" / "NaCl": لازم المادة صح، ولو الطالب ذكر حرف لازم يكون الحرف الصح
        lab, val = [x.strip() for x in correct.split(":", 1)[1].split("|", 1)]
        got, want = tokens(student), tokens(val)
        if not got or len(got) > 5 or _match(want, set(got)) < 1.0:
            return 0.0
        ok_words = {"solution", "sol", "is", "are", "the", "and", "answer", "ans", "sodium",
                    "chloride", "nacl", "salt", "aqueous", "aq", "of"}
        words = re.findall(r"[a-z0-9]{2,}", unicodedata.normalize("NFKC", student or "").lower())
        if any(w not in ok_words for w in words):      # جملة فيها كلام تاني -> مش إجابة "A is NaCl"
            return 0.0
        letters = _letters(student, loose=True)
        return 0.0 if letters and lab.upper() not in letters else 1.0
    if (correct or "").lower().startswith("reagent:"):
        # الطالب كتب الكاشف بس (adding ammonium carbonate) من غير معادلة كاملة
        if re.search(r"->|→|⟶|=", unicodedata.normalize("NFKC", student or "")):
            return 0.0                              # حاول يكتب معادلة: المعادلة هي اللي تتصحح
        want, got = tokens(correct.split(":", 1)[1]), tokens(student)
        return 1.0 if got and len(got) <= 4 and all(w in got for w in want) else 0.0
    if (correct or "").lower().startswith("short-letters:"):
        # إجابة قصيرة بحرف بس (a / A / Solution A). لو الطالب كتب جملة طويلة بنسيبها للبدائل التانية
        extra = [w for w in re.findall(r"[a-z]{2,}", unicodedata.normalize("NFKC", student or "").lower())
                 if w not in ("solution", "sol", "answer", "ans", "and", "is", "the")]
        if extra:                                  # فيها كلام تاني غير الحرف -> مش إجابة حرف
            return 0.0
        want = _letters(correct.split(":", 1)[1], loose=True)
        got = _letters(student, loose=True)
        return len(want & got) / len(want | got) if got else 0.0
    if (correct or "").lower().startswith("letters:"):
        want = _letters(correct.split(":", 1)[1], loose=True)
        got = _letters(student, loose=True)       # a و A نفس الشيء
        return len(want & got) / len(want | got) if got else 0.0
    pairs = _labeled_key(correct)
    if pairs:
        return _score_labeled(student, pairs)
    s_set = set(tokens(student))
    if not s_set:
        return 0.0
    lines = [ln for ln in (correct or "").split("\n") if tokens(ln)]
    if not lines:
        return 0.0
    line_scores = [max(_match(v, s_set) for v in _variants(ln)) for ln in lines]
    result = sum(line_scores) / len(line_scores)
    # لو الإجابة الصحيحة فيها "Solution A" لازم الطالب يذكر نفس الحرف (Solution B غلط)
    gate = {w[-1].upper() for w in tokens(correct) if re.fullmatch(r"solution[a-z]", w)}
    if gate and not all(("solution" + g.lower()) in s_set or g in _letters(student) for g in gate):
        result *= 0.5
    return result


def score_card(c):
    """يقارن بـ ANSWER_KEY لو السؤال موجود فيها، وإلا بإجابة الصفحة. ياخد أحسن إجابة مقبولة."""
    best = 0.0
    for a in (c.get("alts") or [c["correct"]]):
        if isinstance(a, dict):
            page = c.get("correct") or ""
            if a.get("when") and not re.search(a["when"], page, re.I):
                continue                                  # البديل ده بس لو إجابة الصفحة فيها الجزء ده
            if a.get("unless") and re.search(a["unless"], page, re.I):
                continue
            best = max(best, min(_score_parts(c["student"], a["parts"]), a.get("cap", 1.0)))
            continue
        text, cap = a if isinstance(a, tuple) else (a, 1.0)
        best = max(best, min(score_answer(c["student"], text), cap))
    return best


def same_answer(a, b):
    ta, tb = set(tokens(a)), set(tokens(b))
    if not ta or not tb:
        return False
    return len(ta & tb) / len(ta | tb) >= 0.85


FULL_MULTI = 0.95     # للأسئلة اللي درجتها أكتر من 1: الدرجة الكاملة بس لو الإجابة شبه كاملة


def grade_for(s, mx):
    """الدرجة من نسبة الصح (s) والدرجة الكاملة (mx).
    mx = 1: كاملة / نص / صفر. mx = 2 أو 3 أو 4: الدرجة بالنسبة وبخطوة نص درجة."""
    if mx <= 1:
        if s >= FULL_THRESHOLD:
            return mx
        return mx / 2 if s >= HALF_THRESHOLD else 0
    if s >= FULL_MULTI:
        return mx
    if s < 0.2:
        return 0
    return min(math.floor(s * mx * 2 + 0.5) / 2, mx - 0.5)


def fmt(x):
    return int(x) if float(x).is_integer() else round(float(x), 2)


def wait_cards(timeout=25):
    WebDriverWait(driver, timeout).until(
        lambda d: d.execute_script(
            "return document.readyState") == "complete" and d.find_elements(
            By.CSS_SELECTOR, "article[data-grading-card]")
    )


def press_filter(attr, value):
    """يدوس فلتر الصفحة (للعرض بس) لو مش مفعّل."""
    try:
        btn = driver.find_element(By.CSS_SELECTOR, f"button[{attr}='{value}']")
        if btn.get_attribute("aria-pressed") != "true":
            driver.execute_script("arguments[0].click();", btn)
            time.sleep(0.4)
    except Exception:
        pass


def _write_grade(card_id, value):
    """يكتب القيمة في الخانة بالكيبورد (وبـ JavaScript لو فشل)."""
    try:
        inp = driver.find_element(
            By.CSS_SELECTOR, f'article[data-answer-id="{card_id}"] input[data-grade-input]')
        driver.execute_script("arguments[0].scrollIntoView({block:'center'});", inp)
        inp.click()
        inp.send_keys(Keys.CONTROL, "a")
        inp.send_keys(str(value))
        inp.send_keys(Keys.TAB)
    except Exception:
        driver.execute_script(JS_SET_GRADE, card_id, str(value))
    time.sleep(0.15)


def put_grade(card_id, value):
    """يحط الدرجة. لو القيمة المطلوبة هي نفس القيمة الحالية (زي صفر على صفر)
    الموقع مش بيحسبها تعديل، فنكتب 1 الأول وبعدين نرجّعها للقيمة المطلوبة."""
    cur = driver.execute_script(JS_GET_GRADE, card_id)
    try:
        same = abs(float(cur) - float(value)) < 1e-9
    except (TypeError, ValueError):
        same = True
    if same:
        _write_grade(card_id, 1 if float(value) != 1 else 0)
    _write_grade(card_id, value)

    got = driver.execute_script(JS_GET_GRADE, card_id)
    try:
        ok = abs(float(got) - float(value)) < 1e-9
    except (TypeError, ValueError):
        ok = False
    if not ok:
        print(f"   ⚠️ الدرجة ما اتحطتش في الخانة (القيمة الحالية: {got!r})")



try:
    import msvcrt          # ويندوز: عشان نقرا ضغطة مفتاح من غير ما نوقف الكود
except ImportError:
    msvcrt = None

# بيراقب أي زرار/لينك مكتوب عليه Save (أو حفظ) ويرفع علامة لما تدوس عليه
JS_HOOK_SAVE = """
if (!window.__netHooked) {
  window.__netHooked = true; window.__inflight = 0; window.__writes = []; window.__writesAtClick = 0;
  const snip = b => { try {
    if (b == null) return '';
    if (typeof b === 'string') return b.slice(0, 200);
    if (typeof FormData !== 'undefined' && b instanceof FormData)
      return Array.from(b.entries()).map(e => e[0] + '=' + (typeof e[1] === 'string' ? e[1] : '[file]')).join('&').slice(0, 200);
    if (typeof URLSearchParams !== 'undefined' && b instanceof URLSearchParams) return b.toString().slice(0, 200);
    return JSON.stringify(b).slice(0, 200);
  } catch (e) { return ''; } };
  const of = window.fetch;
  if (of) window.fetch = function(input, init) {
    const method = String((init && init.method) || (input && input.method) || 'GET').toUpperCase();
    const url = String((typeof input === 'string' ? input : (input && input.url)) || '');
    const body = snip(init && init.body);
    window.__inflight++;
    return of.apply(this, arguments).then(r => {
      window.__inflight--;
      if (method !== 'GET') window.__writes.push({method: method, url: url, status: r.status, ok: r.ok, body: body});
      return r;
    }, e => {
      window.__inflight--;
      if (method !== 'GET') window.__writes.push({method: method, url: url, status: 0, ok: false, body: body});
      throw e;
    });
  };
  const xo = XMLHttpRequest.prototype.open, xs = XMLHttpRequest.prototype.send;
  XMLHttpRequest.prototype.open = function(m, u) { this.__m = String(m || 'GET').toUpperCase(); this.__u = String(u || ''); return xo.apply(this, arguments); };
  XMLHttpRequest.prototype.send = function(b) {
    const self = this, body = snip(b);
    window.__inflight++;
    this.addEventListener('loadend', function() {
      window.__inflight--;
      if (self.__m !== 'GET') window.__writes.push({method: self.__m, url: self.__u, status: self.status, ok: self.status >= 200 && self.status < 300, body: body});
    });
    return xs.apply(this, arguments);
  };
}
if (!window.__saveHooked) {
  window.__saveHooked = true;
  window.__saveClicked = false;
  document.addEventListener('click', function(e) {
    const el = e.target.closest('button, a, input[type=submit], input[type=button]');
    if (!el) return;
    const txt = ((el.innerText || el.value || el.textContent || '') + '').trim().toLowerCase();
    if (/\\bsave\\b/.test(txt) || txt.indexOf('حفظ') !== -1) {
      window.__saveClicked = true;
      window.__writesAtClick = (window.__writes || []).length;
    }
  }, true);
}
return true;
"""

JS_NET_STATE = """
const w = window.__writes || [];
return {inflight: window.__inflight || 0, writes: w.slice(window.__writesAtClick || 0)};
"""

# بيدوس على أول زرار Save (أو حفظ) ظاهر في الصفحة
JS_CLICK_SAVE = """
const els = Array.from(document.querySelectorAll('button, a, input[type=submit], input[type=button]'));
const el = els.find(e => {
  if (e.offsetParent === null) return false;
  const t = ((e.innerText || e.value || e.textContent || '') + '').trim().toLowerCase();
  return /\\bsave\\b/.test(t) || t.indexOf('حفظ') !== -1;
});
if (!el) return 'notfound';
el.scrollIntoView({block: 'center'});
el.click();
return 'clicked: <' + el.tagName.toLowerCase() + '> ' + ((el.innerText || el.value || '') + '').trim().slice(0, 40);
"""

JS_PAGE_STATE = """
const out = {saved: !!window.__saveClicked, found: 0, grades: {}};
(arguments[0] || []).forEach(id => {
  const c = document.querySelector('article[data-answer-id="' + id + '"]');
  if (!c) return;
  out.found++;
  const inp = c.querySelector('input[data-grade-input]');
  out.grades[id] = inp ? inp.value : null;
});
return out;
"""


def _poll_key():
    if not msvcrt or not msvcrt.kbhit():
        return None
    ch = msvcrt.getwch()
    return "enter" if ch in ("\r", "\n") else ch.lower()


def _verify_save():
    """بعد ما Save اتداس: يستنى الطلب يوصل للسيرفر ويتأكد إنه نجح. يرجّع ok | failed"""
    t0, info = time.time(), None
    while time.time() - t0 < SAVE_VERIFY_TIMEOUT:
        try:
            info = driver.execute_script(JS_NET_STATE)
        except Exception:
            return "ok"                                    # الصفحة اتنقلت (فورم عادي) = اتحفظ
        if info["writes"] and info["inflight"] == 0:
            break
        time.sleep(0.3)
    if not info or not info["writes"]:
        print("❌ Save اتداس بس مفيش أي طلب اتبعت للسيرفر، يعني الدرجات مش اتحفظت. "
              "دوس Save بنفسك (ممكن يكون في رسالة تأكيد محتاجة ضغطة)، وأنا مستنيك.")
        return "failed"
    for w in info["writes"]:
        print(f"   {'✔' if w.get('ok') else '✖'} {w.get('method')} {str(w.get('url'))[:90]} -> {w.get('status')}")
        if SAVE_DEBUG and w.get("body"):
            print(f"      البيانات: {w['body']}")
    if any(not w.get("ok") for w in info["writes"]):
        print("❌ السيرفر رفض الحفظ (الطلب فشل). دوس Save تاني بنفسك، وأنا مستنيك.")
        return "failed"
    print("💾 السيرفر استلم الحفظ")
    return "ok"


def wait_for_save(plan):
    """يستنى لحد ما تدوس Save في المتصفح (أو الصفحة تتغير)، ويرجّع (السبب, آخر درجات اتقرت).
    السبب: saved | enter | s | q"""
    ids = [c["id"] for c, _ in plan]
    while msvcrt and msvcrt.kbhit():          # امسح أي ضغطات قديمة
        msvcrt.getwch()
    try:
        start_url = driver.current_url
        driver.execute_script(JS_HOOK_SAVE)
    except Exception:
        start_url = None
    if AUTO_SAVE:
        print(f"⏳ هدوس Save لوحدي بعد {AUTO_SAVE_DELAY:g} ثانية وأروح للطالب اللي بعده "
              "(CMD: s = اتخطى | q = وقف)")
    else:
        print("⏳ راجع الدرجات وادوس Save في المتصفح، وهيفتح الطالب اللي بعده لوحده "
              "(CMD: Enter = كمّل | s = اتخطى | q = وقف)")
    auto_at = time.time() + AUTO_SAVE_DELAY if AUTO_SAVE else None
    last, gone = {}, 0
    while True:
        k = _poll_key()
        if k in ("enter", "s", "q"):
            try:
                st = driver.execute_script(JS_PAGE_STATE, ids)
                last = st["grades"] or last
            except Exception:
                pass
            return k, last
        if auto_at and time.time() >= auto_at:
            auto_at = None
            try:
                res = driver.execute_script(JS_CLICK_SAVE)
            except Exception:
                res = "clicked"                            # الصفحة اتنقلت وقت الضغط
            if res == "notfound":
                print("⚠️ ملقتش زرار Save في الصفحة. دوس عليه بنفسك (أو Enter في الـ CMD).")
            else:
                print("🖱️ دست", str(res).replace("clicked: ", ""))
        try:
            driver.execute_script(JS_HOOK_SAVE)           # لو الصفحة اتعمل لها render تاني
            st = driver.execute_script(JS_PAGE_STATE, ids)
            if st["grades"]:
                last = st["grades"]
            gone = gone + 1 if st["found"] == 0 else 0
            if start_url and driver.current_url != start_url:
                return "saved", last                       # الصفحة راحت لمكان تاني بعد Save
            if gone >= 2:
                return "saved", last                       # الكروت اختفت = اتحفظت
            if st["saved"]:
                if _verify_save() == "failed":
                    try:
                        driver.execute_script("window.__saveClicked = false;")   # عشان نلقط الضغطة الجاية
                    except Exception:
                        return "saved", last
                    auto_at = None                         # مفيش ضغط أوتوماتيك تاني، دوس انت
                    time.sleep(0.4)
                    continue
                time.sleep(SAVE_WAIT)                      # سيب الطلب يخلص
                try:
                    st = driver.execute_script(JS_PAGE_STATE, ids)
                    last = st["grades"] or last
                except Exception:
                    pass
                return "saved", last
        except Exception:
            try:
                driver.switch_to.alert.accept()            # لو ظهرت رسالة تأكيد بعد Save
            except Exception:
                pass
            return "saved", last                           # الصفحة اتقفلت/اتنقلت وقت القراءة
        time.sleep(0.4)


JS_DIAG_CARDS = """
const arts = Array.from(document.querySelectorAll('article[data-answer-id]'));
const states = {};
arts.forEach(a => {
  const k = (a.getAttribute('data-state') || '؟') + (a.offsetParent === null ? ' (مخفي)' : '');
  states[k] = (states[k] || 0) + 1;
});
return {total: arts.length, states: states};
"""

# ---------------- تشغيل المتصفح ----------------
opts = webdriver.ChromeOptions()
opts.add_argument("--disable-extensions")
opts.add_argument("--no-first-run")
opts.add_argument("--no-default-browser-check")
opts.add_experimental_option("detach", True)        # الكروم ما يقفلش لو الكود وقف
try:
    # Selenium Manager بينزّل الـ driver المطابق لنسخة Chrome تلقائي (محتاج selenium 4.6+)
    driver = webdriver.Chrome(options=opts)
except Exception as e:
    print("⚠️ الـ driver التلقائي فشل، هجرب DRIVER_PATH:", str(e)[:120])
    driver = webdriver.Chrome(service=Service(DRIVER_PATH), options=opts)

driver.get(URL)
input("افتح الكويز، سجّل دخول، وظبط الفلتر (Under Review + التاريخ)، وبعدين دوس Enter... ")

JS_MAX_ROWS = r"""
for (const s of Array.from(document.querySelectorAll('select'))) {
  const vals = Array.from(s.options).map(o => o.value).filter(v => /^\d+$/.test(v)).map(Number);
  if (vals.length > 1 && vals.includes(10)) {
    const mx = Math.max(...vals);
    s.value = String(mx);
    s.dispatchEvent(new Event('input', {bubbles: true}));
    s.dispatchEvent(new Event('change', {bubbles: true}));
    return mx;
  }
}
return 0;
"""
try:
    mx = driver.execute_script(JS_MAX_ROWS)
    if mx:
        print(f"✔ عدد الصفوف في الصفحة = {mx}")
        time.sleep(3)
    else:
        print("ℹ️ مالقيتش قايمة عدد الصفوف، هلف على الصفحات عادي.")
except Exception:
    print("⚠️ مقدرتش أغيّر عدد الصفوف، هلف على الصفحات عادي.")

# ---------- 1) اجمع الطلاب في الفترة ----------
# بيقرا أي جدول: الصف اللي فيه زرار/لينك مكتوب عليه Answers
JS_READ_ROWS = r"""
return Array.from(document.querySelectorAll('tbody tr')).map(r => {
  const tds = Array.from(r.querySelectorAll('td')).map(td => td.textContent.trim());
  const els = Array.from(r.querySelectorAll('a, button, [data-href], [data-url]'));
  const el = els.find(e => /answers/i.test(e.textContent || '') || /answers/i.test(e.getAttribute('href') || ''));
  if (!el) return null;
  let link = el.href || el.getAttribute('data-href') || el.getAttribute('data-url') || '';
  if (!link) { const m = (el.getAttribute('onclick') || '').match(/['"]([^'"]+)['"]/); if (m) link = m[1]; }
  if (link && !/^https?:/.test(link)) { try { link = new URL(link, location.href).href; } catch (e) {} }
  return {cells: tds, link: link, html: el.outerHTML.slice(0, 200)};
}).filter(x => x);
"""

JS_CLICK_NEXT = r"""
for (const tag of ['a', 'button', 'li', 'span']) {
  for (const e of Array.from(document.querySelectorAll(tag))) {
    if ((e.textContent || '').trim().toLowerCase() !== 'next') continue;
    if (e.disabled || e.closest('.disabled, [aria-disabled="true"]')) continue;
    e.click();
    return true;
  }
}
return false;
"""

students, seen = [], set()
page_no = 1
while True:
    time.sleep(0.8)
    data = driver.execute_script(JS_READ_ROWS)
    for _ in range(12):                       # استنى لحد 6 ثواني لو الجدول لسه بيحمّل
        if data:
            break
        time.sleep(0.5)
        data = driver.execute_script(JS_READ_ROWS)
    if not data:                              # تشخيص: ليه مفيش صفوف؟
        info = driver.execute_script("""
            const trs = document.querySelectorAll('tbody tr');
            const last = trs.length ? trs[0].lastElementChild : null;
            return {url: location.href, tableRows: trs.length,
                    firstRow: trs.length ? trs[0].innerText.slice(0, 150) : '',
                    actionsCell: last ? last.innerHTML.slice(0, 300) : ''};
        """)
        print("   🔎 تشخيص:", info)
    print(f"[صفحة {page_no}] لقيت {len(data)} صف")
    new_codes = 0
    for d in data:
        cells = d["cells"]
        t_text = next((c for c in cells
                       if re.fullmatch(r"\d{2}-\d{2}-\d{4} \d{1,2}:\d{2}[ap]m", c)), None)
        code = next((c for c in cells if re.fullmatch(r"\d{4,}", c)), None)
        if not t_text or not code:
            print(f"   ⚠️ مقدرتش أقرا الصف: {cells}")
            continue
        try:
            t = datetime.strptime(t_text, TIME_FORMAT)
        except ValueError:
            print(f"   ⚠️ الوقت '{t_text}' مش مطابق للشكل {TIME_FORMAT}")
            continue
        if code in seen:
            continue
        seen.add(code)
        new_codes += 1
        if not d.get("link"):
            print(f"   ⚠️ كود {code}: مالقيتش لينك الإجابات ({d.get('html')})")
            continue
        if start_dt <= t <= end_dt:
            students.append((code, d["link"], t_text, t))
    if not data or new_codes == 0:            # خلصت الصفحات (أو الصفحة متكررة)
        break
    if not driver.execute_script(JS_CLICK_NEXT):
        break
    time.sleep(1.2)
    page_no += 1

students.sort(key=lambda s: s[3])   # من الأقدم للأحدث
print(f"\nفي {len(students)} طالب في الفترة {START_TIME} → {END_TIME}:")
for i, (c, _, t, _) in enumerate(students, 1):
    print(f"  {i}. {c}  ({t})")
if not students:
    driver.quit()
    raise SystemExit("مفيش طلاب في الفترة دي. راجع START_TIME / END_TIME.")
input("\nراجع القائمة. دوس Enter للبدء... ")

# ---------- 2) طالب طالب ----------
student_answers = {}   # code -> {رقم السؤال: إجابة الطالب}
student_scores = {}    # code -> {رقم السؤال: نسبة التطابق}
summary, details = [], []

for i, (code, link, t, _) in enumerate(students, 1):
    driver.get(link)
    try:
        wait_cards()
    except Exception:
        print(f"⚠️ كود {code}: الصفحة ما حمّلتش الأسئلة.")
    time.sleep(0.5)
    press_filter("data-question-filter", "essay")
    press_filter("data-status-filter", "pending")

    cards = driver.execute_script(JS_READ_CARDS)
    for c in cards:
        k = ANSWER_KEY.get(c["num"])
        if k:
            c["alts"] = [k] if isinstance(k, (str, dict)) else list(k)
            c["correct"] = " // ".join(_alt_text(x) for x in c["alts"])
    print(f"\n--- [{i}/{len(students)}] كود {code} ({t}) | {len(cards)} سؤال مقالي محتاج تصحيح ---")
    if not cards:
        print("   مفيش أسئلة مقالية محتاجة تصحيح عند الطالب ده.")
        try:                                               # تشخيص: الكروت اللي في الصفحة فعلًا
            dg = driver.execute_script(JS_DIAG_CARDS)
            print(f"   (تشخيص) كروت الأسئلة في الصفحة: {dg['total']} | حالاتها: {dg['states'] or 'مفيش'}")
        except Exception:
            pass

    plan = []   # (card, الدرجة اللي اتحطت)
    full = half = zero = skipped = 0
    answers, scores = {}, {}
    for c in cards:
        n, mx = c["num"], c["max"]
        if not c["hasInput"] or mx is None:
            print(f"  س{n}: مفيش خانة Grade، اتخطيته")
            skipped += 1
            continue
        if c["hasImg"] and not c["student"]:
            print(f"  س{n}: ⚠️ الإجابة صورة، صحّحها بإيدك (سبته من غير درجة)")
            skipped += 1
            continue
        if not c["correct"]:
            print(f"  س{n}: ⚠️ مفيش إجابة صحيحة مكتوبة، صحّحه بإيدك (سبته من غير درجة)")
            skipped += 1
            continue

        s = score_card(c)
        g = grade_for(s, mx)
        if g >= mx:
            mark = "✅"; full += 1
        elif g > 0:
            mark = "🟡"; half += 1
        else:
            mark = "❌"; zero += 1
        answers[n], scores[n] = c["student"], s
        plan.append((c, g))
        one_line = lambda x: re.sub(r"\s+", " ", x)[:60]
        print(f"  س{n}: {one_line(c['student'])!r} | الصح: {one_line(c['correct'])!r} "
              f"| {s:.0%} {mark} → {fmt(g)}/{fmt(mx)}")

    # حط الدرجات بعد ما خلص القراءة (من غير ما يدوس Save)
    for c, g in plan:
        put_grade(c["id"], fmt(g))
        if APPROVE_AFTER_SET:
            driver.execute_script(JS_APPROVE, c["id"])
            time.sleep(0.3)

    student_answers[code], student_scores[code] = answers, scores
    print(f"\n✔ خلص الطالب: {full} كاملة | {half} جزئي | {zero} صفر | {skipped} سبتهم ليك")
    if not plan:
        summary.append({"الكود": code, "الحالة": "مفيش حاجة تتصحح", "درجة المقالي": 0,
                        "من": 0, "سبتهم ليك": skipped})
        continue

    ch, last_grades = wait_for_save(plan)
    if ch == "q":
        break
    if ch == "s":
        summary.append({"الكود": code, "الحالة": "اتخطى"})
        continue
    if ch == "saved":
        print("💾 اتحفظ، بنفتح اللي بعده...")

    # الدرجات النهائية بعد تعديلاتك (آخر قيمة اتقرت قبل الـ Save)
    total = tot_max = 0.0
    for c, g in plan:
        raw = last_grades.get(c["id"])
        try:
            v = float(raw)
        except (TypeError, ValueError):
            v = float(g)
        total += v
        tot_max += c["max"]
        details.append({
            "الكود": code, "سؤال": c["num"], "إجابة الطالب": c["student"],
            "الإجابة الصحيحة": c["correct"],
            "نسبة التطابق": round(scores[c["num"]] * 100),
            "الدرجة النهائية": fmt(v), "من": fmt(c["max"]),
        })
    summary.append({"الكود": code, "الحالة": "راجعته",
                    "درجة المقالي": fmt(total), "من": fmt(tot_max),
                    "سبتهم ليك": skipped})
    print(f"📝 {code}: {fmt(total)}/{fmt(tot_max)}")

driver.quit()

# ---------- 3) ملخص الدرجات ----------
with pd.ExcelWriter("scores.xlsx") as xw:
    pd.DataFrame(summary).to_excel(xw, sheet_name="ملخص", index=False)
    pd.DataFrame(details).to_excel(xw, sheet_name="تفاصيل الأسئلة", index=False)

# ---------- 4) المقارنة بين الطلاب (نفس رقم السؤال) ----------
comp = []
for (c1, a1), (c2, a2) in itertools.combinations(student_answers.items(), 2):
    common = [q for q in a1 if q in a2]
    if not common:
        continue
    same = same_wrong = 0
    for q in common:
        if same_answer(a1[q], a2[q]):
            same += 1
            if student_scores[c1][q] < FULL_THRESHOLD and student_scores[c2][q] < FULL_THRESHOLD:
                same_wrong += 1
    comp.append({"كود 1": c1, "كود 2": c2, "أسئلة مشتركة": len(common),
                 "متطابقة": same, "نسبة %": round(100 * same / len(common), 1),
                 "نفس الإجابة الغلط": same_wrong})
if comp:
    df = pd.DataFrame(comp).sort_values(["نفس الإجابة الغلط", "نسبة %"], ascending=False)
    df.to_excel("comparison.xlsx", index=False)
    print(df.head(10))
print("\nخلص: scores.xlsx و comparison.xlsx")
