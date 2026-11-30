-- Prove2me | solution 1 for Hlawka330.advB0Span2p41
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:01:08.723435+00:00
-- url     : https://prove2.me/submissions/f7190622-1352-430b-b43a-7c7882ddfc8d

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
private def cap_adv330B0Span2p41_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p41_0_0_valid : cap_adv330B0Span2p41_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p41_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p41_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p41_0_1_valid : cap_adv330B0Span2p41_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p41_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p41_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p41_0_2_valid : cap_adv330B0Span2p41_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p41_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p41_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p41_0_3_valid : cap_adv330B0Span2p41_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p41_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p41_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p41_0_4_valid : cap_adv330B0Span2p41_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p41_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p41_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p41_0_5_valid : cap_adv330B0Span2p41_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p41_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p41_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p41_0_6_valid : cap_adv330B0Span2p41_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p41_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p41_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p41_0_7_valid : cap_adv330B0Span2p41_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p41_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p41_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p41_0_8_valid : cap_adv330B0Span2p41_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p41_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p41_0 : ChartReplay 64 94 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1979592577872829632470716460423589643378171157198844727079906700872706320845206182396536680833203176352285774753432996391698889832064006591031088247797389952540479837350785061518495527887161180182771910489200174186314672561288921138194209971064373685335206862491208348116926144717311316370935874872934264120116201179249498869986454450311849489054196546680292628599791307892127748937596062188144886215478166644795058208179147333800190655772785151323197386724123647778013427301895944080777683753597107969982989662300228846531625507051847110985058760567799516437601312182660317802693274320350807962496222197393212069024177167982375368262731566977695394293839260416435760600602725796192568912166790909011732243505714954829978798256630703375687393402634502887140390144430989879902636581483637037499274221062760485991981780384854314764605946297426733123787981052974346372519621102541411655368125022529292838862694399306283916446547893333697856016894581049707925557890036140302244006214808362040655223348658685574123952983948509356445406335564804795396370553120706251303105672309606692629490065909976373797289606347725058545594154153156638482463811439998588477173598072458261052493696482761791485781372268154655277509700508181298887532334208163727023979122997391943680874567436231607206941002477315045788398158593049045172313393833653443810172514815197624445598269640571661836055448506361791158774694380272644081229825017605746775206708021236295913412776285106729564874361630816954256101275035199563939434351838047607034164260975456259000122697782019714245557248174687856728162233639602698134839661190441514570802704900857572082032904438038586565095621992048787475874221091308480757401772354070366773869240493811022771287331291433086953512138957530675703900187682391960191433234575556345695506793413094848880045103538824446549095857076301153605778198374690807593027805979508903696579190202872454010422028898256555425370215758620115713449002495627506706087116003666076846093444941046521573862234598333745782804431200941626359370529907691291933869802271867351188245090386458471170937356398623703065884742072878102268525451048753687280045263860921449475812252289082488926161802506828973893250052212221065486509226031695054838247858752071781558286550357379293096058775229926974996622480330711395345194443337951926186917247134391380348889823701600130974555766180687612087373318976736680081892439707145865261393358686591072133991888880958001234992 j.val
  caps := ![cap_adv330B0Span2p41_0_0,cap_adv330B0Span2p41_0_1,cap_adv330B0Span2p41_0_2,cap_adv330B0Span2p41_0_3,cap_adv330B0Span2p41_0_4,cap_adv330B0Span2p41_0_5,cap_adv330B0Span2p41_0_6,cap_adv330B0Span2p41_0_7,cap_adv330B0Span2p41_0_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p41_0_0 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 2100304887472981818886615577600642172842508445407141187693240184598230351443820346743403104294041598060807231300923714914036563390488906698079923799472053162431630050766133631524871464063249620621344194657061776117596260272938475874443604911096064 (-2084010252281835279/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_1 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3499628844317465608297622620437940947807733134904533920829632358898111890359267817737911690432241193564915979182444890364429020029234010471908025028228104656269381987901745819091600223677769723568800341534106678185608085511133789779784657134944384 (-80615153554823301/20000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_2 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 2619186198166794851372463188944429638647433095023639411802495759889561921055335161040263367202440986785482744819877092225712140111918542425067650844779692562753972341293799699904479316876140020272535255502317771848887746792107136732983707710312581 (-512821634771531859873/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_3 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3423651065504614964156686549127616790593696744787904959289425369724604371262136481447617886331389448580965546557539158378540960903279195247465627719655923488678077109386923477933678587319069651388049651356823359028330778326479022437057735258136836 (-1032232991329764307857/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_4 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3543280427769823400125422450946270809131419461064984273191591044190826540044346878617937334735764541880673794715593741695016617479470685640692586605593254193780352861658350999837756965525542548861134432273096430156567648949697434302216475936719366 (-1020258517932887871/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_5 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 3531716215364150932210824098875793922085097549304795260543856848000173719033737025899614553733541690686892957981970988559997269109180035538703228319859154099704996897170034214033455376568561600101480150499233377757056513903270799914870340642386180 (-2033857443174149349789/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_6 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 2688491795037745373980175693414874313885027444591225163403530274836209759078922244160593085843644126435297119554227210816799592034473985498182717641567069549659905379056150431913475815152058318105599058759167552908172676275489913687733324270960903 (-10429725177207859911/2500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_7 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 2563320296948489437894464489119132431455929131141776390307913551330164318102333166461676313019585593972367669741629786205148794130336845771103272999208717305013122104449289495545140631948953234390948321323586113281221685432759759269745293481115911 (-1005221997588502611/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_8 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 2376073804092005841246355350845318476791677614225985881278346075400477254613351229305993566195652724580791652870735995972541097517734485857463603320311128168021603693089410131514261241795900260358365897531936626710328977020181687546718260242972936 (-12898269130094832453/3125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_9 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 2179201850073139849651231958977420374852710832797376625178160337738649870582627807323661611605204578601155497979576543444633853314083893396550878855843540526015085763357561439119349843846733730430137910896904360595564970203252906198245724328349826 (-103611336697739068377/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_10 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 2169325114163750229886911066533504005359224655655390872938688823572575068676249091067760769333192295319924336341745327230795140737879772658430344295928787222595428767015294204312142170460209688273198102981634854143457167703469936001228487160021122 (-2035796805292398873/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_11 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 1875487102637397300541841821882307295805822586798025299304391676988937030769127626262090973669518298245923726224340948416162203389930478390388699815502011625318388170500391378767016689063430249860693430591321005277549903076689214673569514844704897 (-1016337076797566950821/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_12 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 2789659326764300879914802286087987072367675156147130757302468095820905974133227088849595381863970969315788886807482918600776411777618682014026661183078981842697975870091057893716539722010755189927849027540419945852307828093699367076991220135780486 (-2074669319821654311/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_13 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 2436480649186033063047369350847483934670556913232113156643578342645989565540859610779621103460130703325573710089059672445421037995091631709966658123578943949625827168239764519050247731252235438635621336682202807936261856241618892974376775221449222 (-1045385800497910691181/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_14 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 2241408720453937381658658582110464413227554260242643290651801363012409775750682023592379251098336450674731775112619449778331596937957278781789233909187193514216846720267134939774338878463929164188394598954151083566354112353934748776650364379050244 (-103767301466470575753/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_15 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 1813516712346585356063197032006491988776087394874578072136244829732429317306239984730636537468688352373936509345167118441808822424670747169069525454381598371135393875641010720630400273789393043468257573562133297102035936282050025448016190289019010 (-520204266486425493/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_16 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 1855877904771522994683642720315999481262079147938157978101312676316153025289067187835702560002720165516585704402997456375168743744473203968216885406285958642764659067593446769783694885816541020716808062838205315662664425238965744175913520672813186 (-261738088493185712871/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_0_17 : ReplayLeaf 94 9 := (decodeReplayLeaf 16 1519557790964773251781647607882492444955950576896133359431430988338188666368984698684714216296243879850508509214726358308987901242982725240056925242206634856743007512976135754650898232194092913381415424070317859354124617658764037909972843932303489 (-254628209228538075987/62500000000000000000:ℚ) true)

private def tree_adv330B0Span2p41_0 : ChartTree 94 9 :=
  .split 2 false
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p41_0_0)
          (.leaf leaf_adv330B0Span2p41_0_1))
        (.leaf leaf_adv330B0Span2p41_0_2))
      (.split 1 true
        (.leaf leaf_adv330B0Span2p41_0_3)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p41_0_4)
          (.leaf leaf_adv330B0Span2p41_0_5))))
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.split 1 true
            (.leaf leaf_adv330B0Span2p41_0_6)
            (.leaf leaf_adv330B0Span2p41_0_7))
          (.leaf leaf_adv330B0Span2p41_0_8))
        (.split 0 true
          (.split 1 true
            (.leaf leaf_adv330B0Span2p41_0_9)
            (.leaf leaf_adv330B0Span2p41_0_10))
          (.leaf leaf_adv330B0Span2p41_0_11)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv330B0Span2p41_0_12)
          (.leaf leaf_adv330B0Span2p41_0_13))
        (.split 1 true
          (.leaf leaf_adv330B0Span2p41_0_14)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv330B0Span2p41_0_15)
              (.leaf leaf_adv330B0Span2p41_0_16))
            (.leaf leaf_adv330B0Span2p41_0_17)))))

private theorem support_adv330B0Span2p41_0 : ∀ j, ((model_adv330B0Span2p41_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p41_0_0_valid : leaf_adv330B0Span2p41_0_0.Valid model_adv330B0Span2p41_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p41_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_1_valid : leaf_adv330B0Span2p41_0_1.Valid model_adv330B0Span2p41_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p41_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_2_valid : leaf_adv330B0Span2p41_0_2.Valid model_adv330B0Span2p41_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p41_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_3_valid : leaf_adv330B0Span2p41_0_3.Valid model_adv330B0Span2p41_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p41_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_4_valid : leaf_adv330B0Span2p41_0_4.Valid model_adv330B0Span2p41_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv330B0Span2p41_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_5_valid : leaf_adv330B0Span2p41_0_5.Valid model_adv330B0Span2p41_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p41_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_6_valid : leaf_adv330B0Span2p41_0_6.Valid model_adv330B0Span2p41_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) leaf_adv330B0Span2p41_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_7_valid : leaf_adv330B0Span2p41_0_7.Valid model_adv330B0Span2p41_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p41_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_8_valid : leaf_adv330B0Span2p41_0_8.Valid model_adv330B0Span2p41_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p41_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_9_valid : leaf_adv330B0Span2p41_0_9.Valid model_adv330B0Span2p41_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_adv330B0Span2p41_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_10_valid : leaf_adv330B0Span2p41_0_10.Valid model_adv330B0Span2p41_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p41_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_11_valid : leaf_adv330B0Span2p41_0_11.Valid model_adv330B0Span2p41_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 true true) leaf_adv330B0Span2p41_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_12_valid : leaf_adv330B0Span2p41_0_12.Valid model_adv330B0Span2p41_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_adv330B0Span2p41_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_13_valid : leaf_adv330B0Span2p41_0_13.Valid model_adv330B0Span2p41_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p41_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_14_valid : leaf_adv330B0Span2p41_0_14.Valid model_adv330B0Span2p41_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B0Span2p41_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_15_valid : leaf_adv330B0Span2p41_0_15.Valid model_adv330B0Span2p41_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p41_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_16_valid : leaf_adv330B0Span2p41_0_16.Valid model_adv330B0Span2p41_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p41_0_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_0_17_valid : leaf_adv330B0Span2p41_0_17.Valid model_adv330B0Span2p41_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span2p41_0_17 (by decide +kernel)

private theorem valid_adv330B0Span2p41_0 : tree_adv330B0Span2p41_0.Valid model_adv330B0Span2p41_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p41_0_0_valid,leaf_adv330B0Span2p41_0_1_valid⟩,leaf_adv330B0Span2p41_0_2_valid⟩,⟨leaf_adv330B0Span2p41_0_3_valid,⟨leaf_adv330B0Span2p41_0_4_valid,leaf_adv330B0Span2p41_0_5_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv330B0Span2p41_0_6_valid,leaf_adv330B0Span2p41_0_7_valid⟩,leaf_adv330B0Span2p41_0_8_valid⟩,⟨⟨leaf_adv330B0Span2p41_0_9_valid,leaf_adv330B0Span2p41_0_10_valid⟩,leaf_adv330B0Span2p41_0_11_valid⟩⟩,⟨⟨leaf_adv330B0Span2p41_0_12_valid,leaf_adv330B0Span2p41_0_13_valid⟩,⟨leaf_adv330B0Span2p41_0_14_valid,⟨⟨leaf_adv330B0Span2p41_0_15_valid,leaf_adv330B0Span2p41_0_16_valid⟩,leaf_adv330B0Span2p41_0_17_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p41_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p41_0.orders model_adv330B0Span2p41_0.signs := by
    simpa only [model_adv330B0Span2p41_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p41_0.orders model_adv330B0Span2p41_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p41_0.orders model_adv330B0Span2p41_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p41_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p41_0_0_valid
    · exact cap_adv330B0Span2p41_0_1_valid
    · exact cap_adv330B0Span2p41_0_2_valid
    · exact cap_adv330B0Span2p41_0_3_valid
    · exact cap_adv330B0Span2p41_0_4_valid
    · exact cap_adv330B0Span2p41_0_5_valid
    · exact cap_adv330B0Span2p41_0_6_valid
    · exact cap_adv330B0Span2p41_0_7_valid
    · exact cap_adv330B0Span2p41_0_8_valid
  have hExtra : model_adv330B0Span2p41_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p41_0.extra.bound := by
    simp only [model_adv330B0Span2p41_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p41_0.signs i (model_adv330B0Span2p41_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p41_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p41_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p41_0 valid_adv330B0Span2p41_0
private def model_adv330B0Span2p41_1 : ChartReplay 64 11 2 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 408504125561945205882949792031707133962512121909564875627697503050022745029521327459609625202160543371522154093505545882235121119422693260963488228224945250353980545852162231501050384216074788436531268577457232565529634848778959909339919405323975628228022792548927153113392292779340361 j.val
  caps := ![cap_adv330B0Span2p41_0_0,cap_adv330B0Span2p41_0_2]
  extra := asRow 0 0

private def leaf_adv330B0Span2p41_1_0 : ReplayLeaf 11 2 := (decodeReplayLeaf 16 3573759244522301496859972837280692836580200548110595841136153224597501022188148527778627058436584127346084151139911355225799444296434617722693649171542969777684640532535277171950671312453916300885214878610790083192791350694720403106916701026025728 (-523296979379882277/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_1_1 : ReplayLeaf 11 2 := (decodeReplayLeaf 16 3608675182082027316311863128312350033940844395020353428769632793167075943514194992433791587053523179643445929074882383791211665996334567336447734433655715285028816431969738315063309130457297001249662310504278522547308121641453774983113173745230081 (-519544200903567282147/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p41_1 : ChartTree 11 2 :=
  .split 0 false
    (.leaf leaf_adv330B0Span2p41_1_0)
    (.leaf leaf_adv330B0Span2p41_1_1)

private theorem support_adv330B0Span2p41_1 : ∀ j, ((model_adv330B0Span2p41_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p41_1_0_valid : leaf_adv330B0Span2p41_1_0.Valid model_adv330B0Span2p41_1 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_adv330B0Span2p41_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_1_1_valid : leaf_adv330B0Span2p41_1_1.Valid model_adv330B0Span2p41_1 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv330B0Span2p41_1_1 (by decide +kernel)

private theorem valid_adv330B0Span2p41_1 : tree_adv330B0Span2p41_1.Valid model_adv330B0Span2p41_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B0Span2p41_1_0_valid,leaf_adv330B0Span2p41_1_1_valid⟩

theorem middlePrimal_replay_adv330B0Span2p41_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p41_1.orders model_adv330B0Span2p41_1.signs := by
    simpa only [model_adv330B0Span2p41_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p41_1.orders model_adv330B0Span2p41_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p41_1.orders model_adv330B0Span2p41_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p41_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p41_0_0_valid
    · exact cap_adv330B0Span2p41_0_2_valid
  have hExtra : model_adv330B0Span2p41_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p41_1.extra.bound := by
    simp only [model_adv330B0Span2p41_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p41_1.signs i (model_adv330B0Span2p41_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p41_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p41_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p41_1 valid_adv330B0Span2p41_1
private def model_adv330B0Span2p41_2 : ChartReplay 64 39 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 24163657929427015184812759659017043307042970406820393256866770687271254102024460102783834339779476049272270246848964330131509702971617858984071701354001523869228400820090407533126170767751071418443407130033638734966881516074119965378873537045189437887976653108238430287283067362668583672783934257191913745144890781949224533923590669636447992000989130128213603889509342011199298830446306368598530826678416897252764460439708863040803987629818769081177564012959106810918581468754584238239959778181543837827829490416051958453160705185252156321136248786216010622350608668678740962830937132226347330438475958040699172206398517693880844581075461087871277312208838946095300682921520214086075795589466038577874676372224709158079740313584087770668118524548704271503386343262964940446320680387448847245920030334356419394968593276402485597728553371912657122665878033022617157102803040731882000071377751183151934114673888835367989136733004667221868776216887855842625311111015568749847686714726681966582989669097173669423457 j.val
  caps := ![cap_adv330B0Span2p41_0_1,cap_adv330B0Span2p41_0_7,cap_adv330B0Span2p41_0_5,cap_adv330B0Span2p41_0_8,cap_adv330B0Span2p41_0_3,cap_adv330B0Span2p41_0_4,cap_adv330B0Span2p41_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p41_2_0 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 493771183967913135112452084247147293513062872388957186590293986913868334159294532276585577434685305601014266092225056374956912240605398679512964586823736661755299018602333146544235575261795948681211545590120081291569414124473084327939477717811456 (-2056067837759013779517/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_2_1 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 3413978198927123965180999138598085992236509313929715133748286579852153281236618014109177552076515326304318064396233069389640805741257267267215598439531637315394379600639511114824780903290923612063950475337871222457054992351769051339952413627035904 (-257953902748102136793/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_2_2 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2195498425253235278173028743261773320110317935530906991882757098667656503220913362163062023203333093318151416590770953540970314911094558424234442163235258460679421792131464762481664756015230308763262240674908100064626935705157980653738758020169984 (-41869149063691749/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_2_3 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2745911708275950875936643663522281795818999107819235504661049677928333230393653935095611975645409691847667141159557589574278820688486601124577293775086067412494876469725062249036984712813777510360522452634447490115162153765016824958124836511711490 (-2068760545259795297403/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_2_4 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 2932045476223948089176180698248871542235324936673552399603876044923027351033429073470992179324244230262683142081529659389935689452277050908634777247690390723842932907026175819298851857684502998312825171743603946173844554591236502598664552039657602 (-412075501861800114333/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_2_5 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1731051710851551648873490850888243651305821664245645662553318410461402748709566838821646741811563591851066186311687102761859540566632472330960570069664667451341495263034465682700471207543815961799223748468781132480143826365749771240538337502990465 (-2054282084921409106521/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p41_2_6 : ReplayLeaf 39 7 := (decodeReplayLeaf 16 1946345409181679218133377588330892954949704265809551030681391419203934693563361024294829987569709300802974631713281635115919222408148695357389703668223686803300096553601918091670233459378267566666199449223362630983561823837912616686260616201142534 (-1047715774632484302939/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p41_2 : ChartTree 39 7 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv330B0Span2p41_2_0)
            (.leaf leaf_adv330B0Span2p41_2_1))
          (.leaf leaf_adv330B0Span2p41_2_2))
        (.leaf leaf_adv330B0Span2p41_2_3))
      (.leaf leaf_adv330B0Span2p41_2_4))
    (.split 0 false
      (.leaf leaf_adv330B0Span2p41_2_5)
      (.leaf leaf_adv330B0Span2p41_2_6))

private theorem support_adv330B0Span2p41_2 : ∀ j, ((model_adv330B0Span2p41_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p41_2_0_valid : leaf_adv330B0Span2p41_2_0.Valid model_adv330B0Span2p41_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_adv330B0Span2p41_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_2_1_valid : leaf_adv330B0Span2p41_2_1.Valid model_adv330B0Span2p41_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span2p41_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_2_2_valid : leaf_adv330B0Span2p41_2_2.Valid model_adv330B0Span2p41_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B0Span2p41_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_2_3_valid : leaf_adv330B0Span2p41_2_3.Valid model_adv330B0Span2p41_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p41_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_2_4_valid : leaf_adv330B0Span2p41_2_4.Valid model_adv330B0Span2p41_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p41_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_2_5_valid : leaf_adv330B0Span2p41_2_5.Valid model_adv330B0Span2p41_2 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv330B0Span2p41_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p41_2_6_valid : leaf_adv330B0Span2p41_2_6.Valid model_adv330B0Span2p41_2 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) leaf_adv330B0Span2p41_2_6 (by decide +kernel)

private theorem valid_adv330B0Span2p41_2 : tree_adv330B0Span2p41_2.Valid model_adv330B0Span2p41_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B0Span2p41_2_0_valid,leaf_adv330B0Span2p41_2_1_valid⟩,leaf_adv330B0Span2p41_2_2_valid⟩,leaf_adv330B0Span2p41_2_3_valid⟩,leaf_adv330B0Span2p41_2_4_valid⟩,⟨leaf_adv330B0Span2p41_2_5_valid,leaf_adv330B0Span2p41_2_6_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p41_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p41_2.orders model_adv330B0Span2p41_2.signs := by
    simpa only [model_adv330B0Span2p41_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p41_2.orders model_adv330B0Span2p41_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p41_2.orders model_adv330B0Span2p41_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p41_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p41_0_1_valid
    · exact cap_adv330B0Span2p41_0_7_valid
    · exact cap_adv330B0Span2p41_0_5_valid
    · exact cap_adv330B0Span2p41_0_8_valid
    · exact cap_adv330B0Span2p41_0_3_valid
    · exact cap_adv330B0Span2p41_0_4_valid
    · exact cap_adv330B0Span2p41_0_6_valid
  have hExtra : model_adv330B0Span2p41_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p41_2.extra.bound := by
    simp only [model_adv330B0Span2p41_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p41_2.signs i (model_adv330B0Span2p41_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p41_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p41_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p41_2 valid_adv330B0Span2p41_2

private def model_adv330B0Span2p41_3 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 83679070963198326653875786543938859002060636246119657418237765369800199248281313325461806436966160213233112093344373691683316084310034124181658446870906416 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p41_3_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3463225887445345773564313654932774293547712883510316014407756704041622520318251474170385899317951996283627779968593354314879684927428331428415176907200578931871070784613436051353808009255722235208463038816433831543323351148581181317142966844579840 (-1047517537902821979/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p41_3 : ChartTree 6 0 :=
  .leaf leaf_adv330B0Span2p41_3_0

private theorem support_adv330B0Span2p41_3 : ∀ j, ((model_adv330B0Span2p41_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p41_3_0_valid : leaf_adv330B0Span2p41_3_0.Valid model_adv330B0Span2p41_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p41_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p41_3_0 (by decide +kernel)

private theorem valid_adv330B0Span2p41_3 : tree_adv330B0Span2p41_3.Valid model_adv330B0Span2p41_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p41_3_0_valid

theorem middlePrimal_replay_adv330B0Span2p41_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p41_3.orders model_adv330B0Span2p41_3.signs := by
    simpa only [model_adv330B0Span2p41_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p41_3.orders model_adv330B0Span2p41_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p41_3.orders model_adv330B0Span2p41_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p41_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p41_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p41_3.extra.bound := by
    simp only [model_adv330B0Span2p41_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p41_3.signs i (model_adv330B0Span2p41_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p41_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p41_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p41_3 valid_adv330B0Span2p41_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p41_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p41_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p41_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p41_3 p ha hb X h

#print axioms solution
