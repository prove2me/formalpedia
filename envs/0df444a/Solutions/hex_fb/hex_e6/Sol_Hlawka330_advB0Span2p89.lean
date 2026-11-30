-- Prove2me | solution 1 for Hlawka330.advB0Span2p89
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:32:51.623244+00:00
-- url     : https://prove2.me/submissions/42890f5a-1fa7-4f2d-88f7-a3a9da58605c

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span2p89_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p89_0_0_valid : cap_adv330B0Span2p89_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p89_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p89_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p89_0_1_valid : cap_adv330B0Span2p89_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p89_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p89_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p89_0_2_valid : cap_adv330B0Span2p89_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p89_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p89_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p89_0_3_valid : cap_adv330B0Span2p89_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p89_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p89_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p89_0_4_valid : cap_adv330B0Span2p89_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p89_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p89_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p89_0_5_valid : cap_adv330B0Span2p89_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p89_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p89_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p89_0_6_valid : cap_adv330B0Span2p89_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p89_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p89_0 : ChartReplay 64 38 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 263594880007371613847772806366184786511429651174170275893750153172215399890189314900781748981286840987399769592237033748746540040077420513137531786011040967014841487461305024985670960501277032509340515671330414674940086497013081500705194786165249767994665486771778163349779939562569326867208738501591924703041580331631974524187059872851039768293728834901844330147238978625572319800276080927619090557625635554569303383225755763050254242262873985695112515594455703970075486125257970734285464155796754505464200461869955428883069524676206684346233612297572261188463509831291353389254181028510665930155931080518005492977873619475457532594546735312496851957985253434570146380028882448983604355741956905490529498228855160511146877872655303733085004146269399984493983459413706104473126282351508395534115509068797887194764931260816842302197869870587732062124479901018489776481872899703937177110074683964019583817343199605402238323478425613359000100785798872543220608738998373602701646028657013 j.val
  caps := ![cap_adv330B0Span2p89_0_0,cap_adv330B0Span2p89_0_1,cap_adv330B0Span2p89_0_2,cap_adv330B0Span2p89_0_3,cap_adv330B0Span2p89_0_4,cap_adv330B0Span2p89_0_5,cap_adv330B0Span2p89_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p89_0_0 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 250001782096034503731008169815107220790441997333165412208846723205621543725287864216615564129791730386413868487241404136728353784016286039126202597764122821214183940090346518621068281040236759859563661523515836322898266642553064504497529378255104 (-130238422607213068167/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p89_0_1 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1695250203671889741811624046876554176202342360960141878176294224362917358614040841249086479083992153972743940600484566431861640338448484461497204577882253481653953231430293559588860326056441271068137501189923798354960095458802488565450566449762434 (-206248348713491894319/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p89_0_2 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 465857130407475197652508722754610554568690524297133022657282514954962745253696061145551612198783391127029746441120207882505549287948046986201719402730355143235022098171208047518998576264485595771307528195635779200954549730459009486852518595924098 (-2084616272085265761033/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p89_0_3 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 613515074590392806602265664825818275445693964405273524664293152869842825291378019070751811868055812564670961027016559171942358269889412686620251439378016414913501400516625742741841278002722742357918713845370081331845637340761176605733023123361922 (-2051219310798531200193/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p89_0_4 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1119174233602432220769609419231887991530620117433771947813019362436343816339369164342928757768287432191635139646337792461229193571110087723583712747635722543184960200101004374803509760243709490783761790164866940778838125332087827002925320078123138 (-412604085127812450891/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p89_0_5 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2135025863751339979710967902546821939938923503060908391917193384809634224451115747277725813375438384541134803501838005924875727290951160904341418138055988199008348538243964252053964337700290464800667981728021446660610196290988948631382401561571458 (-2033375220997302906657/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p89_0_6 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 571361033410706802729006212926907167281445719730984394463839858685319066452668374688594098865270713939034769104022950257110563307192612091143222919866333817931921969385928670162205337469394234400549788012204414685117231441972852580888322016878722 (-103413228255510598821/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p89_0_7 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1445057706662883012300842717439925599662942559491294107642982291548532657575463548059377334312206421577375874875174911541398871356166517600514165926205493403933301060096145383941800456429885080852855233525463290042585331368488637466206048864751746 (-419459634094046442033/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p89_0 : ChartTree 38 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p89_0_0)
          (.leaf leaf_adv330B0Span2p89_0_1))
        (.leaf leaf_adv330B0Span2p89_0_2))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p89_0_3)
          (.leaf leaf_adv330B0Span2p89_0_4))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p89_0_5)
          (.leaf leaf_adv330B0Span2p89_0_6))))
    (.leaf leaf_adv330B0Span2p89_0_7)

private theorem support_adv330B0Span2p89_0 : ∀ j, ((model_adv330B0Span2p89_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p89_0_0_valid : leaf_adv330B0Span2p89_0_0.Valid model_adv330B0Span2p89_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p89_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p89_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p89_0_1_valid : leaf_adv330B0Span2p89_0_1.Valid model_adv330B0Span2p89_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p89_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p89_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p89_0_2_valid : leaf_adv330B0Span2p89_0_2.Valid model_adv330B0Span2p89_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p89_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p89_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p89_0_3_valid : leaf_adv330B0Span2p89_0_3.Valid model_adv330B0Span2p89_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p89_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p89_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p89_0_4_valid : leaf_adv330B0Span2p89_0_4.Valid model_adv330B0Span2p89_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p89_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p89_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p89_0_5_valid : leaf_adv330B0Span2p89_0_5.Valid model_adv330B0Span2p89_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p89_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv330B0Span2p89_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p89_0_6_valid : leaf_adv330B0Span2p89_0_6.Valid model_adv330B0Span2p89_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p89_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_adv330B0Span2p89_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p89_0_7_valid : leaf_adv330B0Span2p89_0_7.Valid model_adv330B0Span2p89_0 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p89_0) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p89_0_7 (by decide +kernel)

private theorem valid_adv330B0Span2p89_0 : tree_adv330B0Span2p89_0.Valid model_adv330B0Span2p89_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p89_0_0_valid,leaf_adv330B0Span2p89_0_1_valid⟩,leaf_adv330B0Span2p89_0_2_valid⟩,⟨⟨leaf_adv330B0Span2p89_0_3_valid,leaf_adv330B0Span2p89_0_4_valid⟩,⟨leaf_adv330B0Span2p89_0_5_valid,leaf_adv330B0Span2p89_0_6_valid⟩⟩⟩,leaf_adv330B0Span2p89_0_7_valid⟩

theorem middlePrimal_replay_adv330B0Span2p89_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p89_0.orders model_adv330B0Span2p89_0.signs := by
    simpa only [model_adv330B0Span2p89_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p89_0.orders model_adv330B0Span2p89_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p89_0.orders model_adv330B0Span2p89_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p89_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p89_0_0_valid
    · exact cap_adv330B0Span2p89_0_1_valid
    · exact cap_adv330B0Span2p89_0_2_valid
    · exact cap_adv330B0Span2p89_0_3_valid
    · exact cap_adv330B0Span2p89_0_4_valid
    · exact cap_adv330B0Span2p89_0_5_valid
    · exact cap_adv330B0Span2p89_0_6_valid
  have hExtra : model_adv330B0Span2p89_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p89_0.extra.bound := by
    simp only [model_adv330B0Span2p89_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p89_0.signs i (model_adv330B0Span2p89_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p89_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p89_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p89_0 valid_adv330B0Span2p89_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p89_0 p ha hb X h

#print axioms solution
