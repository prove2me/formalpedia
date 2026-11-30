-- Prove2me | solution 1 for Hlawka330.advB0Span2p27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:46:47.29442+00:00
-- url     : https://prove2.me/submissions/bc759e27-fb9c-40ce-9576-5cf369594386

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
private def cap_adv330B0Span2p27_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p27_0_0_valid : cap_adv330B0Span2p27_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p27_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p27_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p27_0_1_valid : cap_adv330B0Span2p27_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p27_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p27_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p27_0_2_valid : cap_adv330B0Span2p27_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p27_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p27_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1761571684321/2000000000000:ℚ),(5958049/20000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p27_0_3_valid : cap_adv330B0Span2p27_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p27_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p27_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4128705228821/5000000000000:ℚ),(10199801/25000000:ℚ),(72769/6250000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p27_0_4_valid : cap_adv330B0Span2p27_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p27_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p27_0_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3578257317303/5000000000000:ℚ),(25904081/50000000:ℚ),(4778831/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p27_0_5_valid : cap_adv330B0Span2p27_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p27_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p27_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1609332908053/2000000000000:ℚ),(40601759/100000000:ℚ),(9989031/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p27_0_6_valid : cap_adv330B0Span2p27_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p27_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p27_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p27_0_7_valid : cap_adv330B0Span2p27_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p27_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p27_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p27_0_8_valid : cap_adv330B0Span2p27_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p27_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p27_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p27_0_9_valid : cap_adv330B0Span2p27_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p27_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p27_0 : ChartReplay 64 71 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 62435482893418965558265069085072956660880954998384256756980685955158570597536550587638662655233524273560439967837948281130744536002674467014590572128679798997521064167353253788200173181576343950670169153099595103256803139450552883801057483459342029330224929503944718867959263456039577202325926810383085279718474879039827425921148575561582861515097491720990163148735796461250139477640658782366804487613772697436135633334460274008005059658707061410018403073947504992007108436311384413796143208256653086949498329863868375318896682789322366469389526159140849429172084049821740570748717045573983893645335242818109594487519389285537977338877119518756734761921081998160509149765302242466513919935685952994726996005386316589840971748059636168430828598818817079414761134206804798449582431614057941720397154696550892930222480313251275384484520757792834676593516414156995180115979587535347132662650986631221561178843958601370413802617507989656541885769658821292805240982479336622065048521402918290405723070009048333969378066602393901768681245839727365865311295379966501395706810779835727689958485705573092790656716017400947923123608801170168469148673466986866258709302272567355073976073439627529568603590288023706694298252485219665300630246200267727401131269045509046784072204949610318369852200790047614299643243747348972133319280994292447825286131921502397267435952710039885544663815830037226208064263349889263808028314449323411212783482981288615511761290204991642917020437353878819154975628882198630499141107788936938957153357379840969521259986303778310024712635887332794777443701851472157159110122928303699692183952367001547815478264674266915313907553860858914506162414859366618912741764758129509828207710520713914294614274780864936486970182224918089589295492269348972892122558202982027424130018615933232410367716886856213633235481738565761189394 j.val
  caps := ![cap_adv330B0Span2p27_0_0,cap_adv330B0Span2p27_0_1,cap_adv330B0Span2p27_0_2,cap_adv330B0Span2p27_0_3,cap_adv330B0Span2p27_0_4,cap_adv330B0Span2p27_0_5,cap_adv330B0Span2p27_0_6,cap_adv330B0Span2p27_0_7,cap_adv330B0Span2p27_0_8,cap_adv330B0Span2p27_0_9]
  extra := asRow 0 0

private def leaf_adv330B0Span2p27_0_0 : ReplayLeaf 71 10 := (decodeReplayLeaf 12 8315678856067552949674092307532608385258961998451225333524327470431928068258906001116719145592122916569539679487359564104222712726419572002429137357306737619586519294016753928794964224 (-208907323696865422503/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_1 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 3334605150515231027439890206472026970773563883218462458643662055822641334321894289312333091859031411524591793310520302930753070779118872965094472075483189729609471575875964358523415609014122601687642801801272984288324829350848543194656002971697408 (-261416649253424487/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_2 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 3206496183692840589053566692738391336975305658166525378698286276335271583945100165876560100866360923557471601027341831190778471745948278360314023604721739914745515636730371021590636187315411821475399882193301787184084211941550395894654717674029314 (-2072262530383417371/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_3 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 3041503589926671598940101283551357261394004006035722037690729092388037623261724619226751801534703607400960790865432707488553589814688865544347111840467435950676310968270826192264427967567160704200241306106121616981203388626033988060855909447008515 (-1037906642171273949057/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_4 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 3089583828933579139716043365511467101974973213821100579115095970924849213246246540687054199492446014992888398722872806805729404297029738726206671894436294884769754728795698907933041873061376906795462274233836377494182149113262188080665966881702149 (-2078238780760894971/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_5 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 2884083776801743663179505459559232618890592804437069005831822589789649308415324466028004605612645396120140032474241866891334050728789048749133534471151685375502662369378385878914547546338414612622717670390241510282588659856046939198759957762490626 (-83620990772366265693/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_6 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 1105917491595788464971657863719149750423254229377221027334829877787771895166922913626269822866688689385610423984488746093798009689947307984270055433882401682750320387924359218722913824727628308966950704244812030642612559536582305908259358809161984 (-1003803345382974778887/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_7 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 1805950495532050783173289175484941382063130903191238139109401759331672749196474140824628814136225375646637087045881422400566285009865984327747540602884364883362915836454546969309030806803715377604566059075666362568783125655970925149789265177248000 (-404701832868253026813/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_8 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 2949552113695091641882968555790987373260022783852732247838567992622883878917941137291004021736980224984214781232443212558539225393111929019810164091594920368724085367130480832686069465435057547197372691409324470015108022821625361061792469829714178 (-2005587467103155018001/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_9 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 2593903067004098772847176404600965758263738922369377264570149784618953007992122233619702788159375384488026055175872621893842662841297229786514587127384876158840574279535733354661042342482752153767938702854772984273824549455167697235736512377118978 (-2091902902461633351429/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_10 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 1011755881142886832477930836420745258704966694706167703718315992403165881400650112529262891356106626417654188546026278333802431261634063659588332594392087374297252484628391709385703251982250544804093340270877094494373784018370748348984902495019138 (-401353998678195819357/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_11 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 1843434452150239749881087323650454433955265506079084792372482116009030306118548938385697431922199617497645002750592085674116402043628769441379349207789156336050663589665659342194496601065828425839989352647288811225926528249558970742276869322866952 (-1619162529700971/400000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_12 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 2951598881562809267733500517502715025142424838506680885020323276340039589835879486939227794718804999522791641243041856947839630662719723551006546189462600365543100766603288244604742061319513024797501645098033618044384185859850362437497219097174145 (-10044900441822627/2500000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_13 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 2556931974464751411733734603920738423946215926824980881238300860162727158599329795764135503785999105217717822141353691928579491333984551172002192331910740672194599463510520465286259864521416763178471581945793454673042594044735344628431498336485640 (-418172458452748179531/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_14 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 1455863484520679414606735490875178006341369340721131387369828789075133741897138362848258872239119943893304019342157113066879328665622580538704475615508326888940724867030473363496873829384202345310556326292562219457972784093716765354435224807878786 (-2023649569025544116589/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_0_15 : ReplayLeaf 71 10 := (decodeReplayLeaf 16 2004439521191684994021313743781516661435535348643541271661714599435932063546859240544028720737081714290341939235985766174603635034046026513484890418612365206526056560306117116836139773614073112054699987772533390966420607781090088103620620499148929 (-519678407815537341819/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p27_0 : ChartTree 71 10 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv330B0Span2p27_0_0)
          (.leaf leaf_adv330B0Span2p27_0_1))
        (.split 1 false
          (.leaf leaf_adv330B0Span2p27_0_2)
          (.split 1 true
            (.split 0 false
              (.leaf leaf_adv330B0Span2p27_0_3)
              (.leaf leaf_adv330B0Span2p27_0_4))
            (.leaf leaf_adv330B0Span2p27_0_5))))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv330B0Span2p27_0_6)
          (.leaf leaf_adv330B0Span2p27_0_7))
        (.split 1 false
          (.leaf leaf_adv330B0Span2p27_0_8)
          (.leaf leaf_adv330B0Span2p27_0_9))))
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p27_0_10)
          (.leaf leaf_adv330B0Span2p27_0_11))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p27_0_12)
          (.leaf leaf_adv330B0Span2p27_0_13)))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p27_0_14)
        (.leaf leaf_adv330B0Span2p27_0_15)))

private theorem support_adv330B0Span2p27_0 : ∀ j, ((model_adv330B0Span2p27_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p27_0_0_valid : leaf_adv330B0Span2p27_0_0.Valid model_adv330B0Span2p27_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p27_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_1_valid : leaf_adv330B0Span2p27_0_1.Valid model_adv330B0Span2p27_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p27_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_2_valid : leaf_adv330B0Span2p27_0_2.Valid model_adv330B0Span2p27_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B0Span2p27_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_3_valid : leaf_adv330B0Span2p27_0_3.Valid model_adv330B0Span2p27_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p27_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_4_valid : leaf_adv330B0Span2p27_0_4.Valid model_adv330B0Span2p27_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p27_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_5_valid : leaf_adv330B0Span2p27_0_5.Valid model_adv330B0Span2p27_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 1 true true) leaf_adv330B0Span2p27_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_6_valid : leaf_adv330B0Span2p27_0_6.Valid model_adv330B0Span2p27_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p27_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_7_valid : leaf_adv330B0Span2p27_0_7.Valid model_adv330B0Span2p27_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p27_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_8_valid : leaf_adv330B0Span2p27_0_8.Valid model_adv330B0Span2p27_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv330B0Span2p27_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_9_valid : leaf_adv330B0Span2p27_0_9.Valid model_adv330B0Span2p27_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv330B0Span2p27_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_10_valid : leaf_adv330B0Span2p27_0_10.Valid model_adv330B0Span2p27_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p27_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_11_valid : leaf_adv330B0Span2p27_0_11.Valid model_adv330B0Span2p27_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p27_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_12_valid : leaf_adv330B0Span2p27_0_12.Valid model_adv330B0Span2p27_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p27_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_13_valid : leaf_adv330B0Span2p27_0_13.Valid model_adv330B0Span2p27_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p27_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_14_valid : leaf_adv330B0Span2p27_0_14.Valid model_adv330B0Span2p27_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_adv330B0Span2p27_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_0_15_valid : leaf_adv330B0Span2p27_0_15.Valid model_adv330B0Span2p27_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true) leaf_adv330B0Span2p27_0_15 (by decide +kernel)

private theorem valid_adv330B0Span2p27_0 : tree_adv330B0Span2p27_0.Valid model_adv330B0Span2p27_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p27_0_0_valid,leaf_adv330B0Span2p27_0_1_valid⟩,⟨leaf_adv330B0Span2p27_0_2_valid,⟨⟨leaf_adv330B0Span2p27_0_3_valid,leaf_adv330B0Span2p27_0_4_valid⟩,leaf_adv330B0Span2p27_0_5_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p27_0_6_valid,leaf_adv330B0Span2p27_0_7_valid⟩,⟨leaf_adv330B0Span2p27_0_8_valid,leaf_adv330B0Span2p27_0_9_valid⟩⟩⟩,⟨⟨⟨leaf_adv330B0Span2p27_0_10_valid,leaf_adv330B0Span2p27_0_11_valid⟩,⟨leaf_adv330B0Span2p27_0_12_valid,leaf_adv330B0Span2p27_0_13_valid⟩⟩,⟨leaf_adv330B0Span2p27_0_14_valid,leaf_adv330B0Span2p27_0_15_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p27_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p27_0.orders model_adv330B0Span2p27_0.signs := by
    simpa only [model_adv330B0Span2p27_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p27_0.orders model_adv330B0Span2p27_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p27_0.orders model_adv330B0Span2p27_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p27_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p27_0_0_valid
    · exact cap_adv330B0Span2p27_0_1_valid
    · exact cap_adv330B0Span2p27_0_2_valid
    · exact cap_adv330B0Span2p27_0_3_valid
    · exact cap_adv330B0Span2p27_0_4_valid
    · exact cap_adv330B0Span2p27_0_5_valid
    · exact cap_adv330B0Span2p27_0_6_valid
    · exact cap_adv330B0Span2p27_0_7_valid
    · exact cap_adv330B0Span2p27_0_8_valid
    · exact cap_adv330B0Span2p27_0_9_valid
  have hExtra : model_adv330B0Span2p27_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p27_0.extra.bound := by
    simp only [model_adv330B0Span2p27_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p27_0.signs i (model_adv330B0Span2p27_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p27_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p27_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p27_0 valid_adv330B0Span2p27_0

private def model_adv330B0Span2p27_1 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 33642961786057364227165366336552270804843519859160695310778050943594015523879 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p27_1_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 12 806250207074547129645667597903791278027333096063288346968200664419536490973257803737848937336555460787102524347005065336458527035882924553123030079004380160691515910591577577406140416 (-1037705141930160067383/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p27_1 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p27_1_0

private theorem support_adv330B0Span2p27_1 : ∀ j, ((model_adv330B0Span2p27_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p27_1_0_valid : leaf_adv330B0Span2p27_1_0.Valid model_adv330B0Span2p27_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p27_1_0 (by decide +kernel)

private theorem valid_adv330B0Span2p27_1 : tree_adv330B0Span2p27_1.Valid model_adv330B0Span2p27_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p27_1_0_valid

theorem middlePrimal_replay_adv330B0Span2p27_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p27_1.orders model_adv330B0Span2p27_1.signs := by
    simpa only [model_adv330B0Span2p27_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p27_1.orders model_adv330B0Span2p27_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p27_1.orders model_adv330B0Span2p27_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p27_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p27_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p27_1.extra.bound := by
    simp only [model_adv330B0Span2p27_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p27_1.signs i (model_adv330B0Span2p27_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p27_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p27_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p27_1 valid_adv330B0Span2p27_1
private def cap_adv330B0Span2p27_2_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p27_2_0_valid : cap_adv330B0Span2p27_2_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p27_2_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p27_2 : ChartReplay 64 12 2 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 15576899415668546906884603703654717156781283854527113013869934258134748664622477656655655916408598686090358376468544520184514713461852049220513442173962879860572637987927806829030902927232806039470194038996912217182237575505457682743239190724132028410218327536018782869044060459056900882727184206469985347620485 j.val
  caps := ![cap_adv330B0Span2p27_2_0,cap_adv330B0Span2p27_0_9]
  extra := asRow 0 0

private def leaf_adv330B0Span2p27_2_0 : ReplayLeaf 12 2 := (decodeReplayLeaf 16 540113102868486354091412835716076145217964838239136862095751054447498286488838647472143926288131954044368059027150301089772649244999012763940449652433989007381052907638134532922843256946557850501151659986916384195786340886108658442922475261886595 (-1042048560702616368627/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_2_1 : ReplayLeaf 12 2 := (decodeReplayLeaf 16 803243579537927973880576116694285086387698919009003438692260867046910691942675264744833029565701649651132309652367187035447374753142707368619714892112803624720275720413723260499797229131722292657421901762601546823279918087341897261431989750538753 (-262078699940523684123/62500000000000000000:ℚ) true)

private def tree_adv330B0Span2p27_2 : ChartTree 12 2 :=
  .split 1 true
    (.leaf leaf_adv330B0Span2p27_2_0)
    (.leaf leaf_adv330B0Span2p27_2_1)

private theorem support_adv330B0Span2p27_2 : ∀ j, ((model_adv330B0Span2p27_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p27_2_0_valid : leaf_adv330B0Span2p27_2_0.Valid model_adv330B0Span2p27_2 ((tailRatioRanges (1:ℚ)).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true false) leaf_adv330B0Span2p27_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_2_1_valid : leaf_adv330B0Span2p27_2_1.Valid model_adv330B0Span2p27_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p27_2_1 (by decide +kernel)

private theorem valid_adv330B0Span2p27_2 : tree_adv330B0Span2p27_2.Valid model_adv330B0Span2p27_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B0Span2p27_2_0_valid,leaf_adv330B0Span2p27_2_1_valid⟩

theorem middlePrimal_replay_adv330B0Span2p27_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p27_2.orders model_adv330B0Span2p27_2.signs := by
    simpa only [model_adv330B0Span2p27_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p27_2.orders model_adv330B0Span2p27_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p27_2.orders model_adv330B0Span2p27_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p27_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p27_2_0_valid
    · exact cap_adv330B0Span2p27_0_9_valid
  have hExtra : model_adv330B0Span2p27_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p27_2.extra.bound := by
    simp only [model_adv330B0Span2p27_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p27_2.signs i (model_adv330B0Span2p27_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p27_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p27_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p27_2 valid_adv330B0Span2p27_2
private def model_adv330B0Span2p27_3 : ChartReplay 64 13 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1495983683374582923665728565977845538130667218624728600824344520683322793856927543473054334981353564464928337069079820180544919727598228308143477511062551111742039581829384824752066167027635033236527334154584873073335799060936987322772515827299822191503040737134398738039904303473089705620518624548320128966025011596930949914337716032910 j.val
  caps := ![cap_adv330B0Span2p27_0_0,cap_adv330B0Span2p27_0_2,cap_adv330B0Span2p27_0_9]
  extra := asRow 0 0

private def leaf_adv330B0Span2p27_3_0 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 155862155253214698285737416055426373628074822975092847135943216667248707186892105180723071331695799072065617110162742350607912389267050202332122666845515224969934219352234419958065308884861233233000656792203997002936808744513821069381552617959553 (-2066741479248386344551/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_3_1 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 1041311386271860813207031783363059541373855085230187379043645872624016266813611973623558430843397276779260192113956109933922184048885215420092665617389652479974594340037648209040892492516589167030409174501982519855866449758221197642488925521576070 (-514303034721114626949/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_3_2 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 1445553275579288837537094626374669832281854773444522754185883542301642149574334948831184973863095808724079610410706559114477671268759510810478170357436137788185347947917508727661517462712928066558635787555761383796168589555087018804254894872727681 (-1039164588998498223/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p27_3 : ChartTree 13 3 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv330B0Span2p27_3_0)
      (.leaf leaf_adv330B0Span2p27_3_1))
    (.leaf leaf_adv330B0Span2p27_3_2)

private theorem support_adv330B0Span2p27_3 : ∀ j, ((model_adv330B0Span2p27_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p27_3_0_valid : leaf_adv330B0Span2p27_3_0.Valid model_adv330B0Span2p27_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p27_3_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_3_1_valid : leaf_adv330B0Span2p27_3_1.Valid model_adv330B0Span2p27_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p27_3_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_3_2_valid : leaf_adv330B0Span2p27_3_2.Valid model_adv330B0Span2p27_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p27_3_2 (by decide +kernel)

private theorem valid_adv330B0Span2p27_3 : tree_adv330B0Span2p27_3.Valid model_adv330B0Span2p27_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p27_3_0_valid,leaf_adv330B0Span2p27_3_1_valid⟩,leaf_adv330B0Span2p27_3_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p27_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p27_3.orders model_adv330B0Span2p27_3.signs := by
    simpa only [model_adv330B0Span2p27_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p27_3.orders model_adv330B0Span2p27_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p27_3.orders model_adv330B0Span2p27_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p27_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p27_0_0_valid
    · exact cap_adv330B0Span2p27_0_2_valid
    · exact cap_adv330B0Span2p27_0_9_valid
  have hExtra : model_adv330B0Span2p27_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p27_3.extra.bound := by
    simp only [model_adv330B0Span2p27_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p27_3.signs i (model_adv330B0Span2p27_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p27_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p27_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p27_3 valid_adv330B0Span2p27_3

private def model_adv330B0Span2p27_4 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 172522110467718770459249812659874720058016860192242585749109661893997504707928 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p27_4_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 1045424795815938920677350173667990779524343027702599289432169521341679182524109198613862730236443019381806018185256465351477360781664994527594450202705397993308400578053756217951462712049662400033727475835001016081096810581508263827474429708279808 (-1027335099361189925787/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p27_4 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p27_4_0

private theorem support_adv330B0Span2p27_4 : ∀ j, ((model_adv330B0Span2p27_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p27_4_0_valid : leaf_adv330B0Span2p27_4_0.Valid model_adv330B0Span2p27_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p27_4_0 (by decide +kernel)

private theorem valid_adv330B0Span2p27_4 : tree_adv330B0Span2p27_4.Valid model_adv330B0Span2p27_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p27_4_0_valid

theorem middlePrimal_replay_adv330B0Span2p27_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p27_4.orders model_adv330B0Span2p27_4.signs := by
    simpa only [model_adv330B0Span2p27_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p27_4.orders model_adv330B0Span2p27_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p27_4.orders model_adv330B0Span2p27_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p27_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p27_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p27_4.extra.bound := by
    simp only [model_adv330B0Span2p27_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p27_4.signs i (model_adv330B0Span2p27_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p27_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p27_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p27_4 valid_adv330B0Span2p27_4

private def model_adv330B0Span2p27_5 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 172544475652690033289958903137079516999374443508816369549272324501485386766796 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p27_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 832572841020950693081382026718105615104278923870790562600340463618617271896426734804574256834095788240791923925957378396927211723860869287051410558413049037537416515309548802253942783131441009458606721467498699207555590718225288716884858794713088 (-1979103750523181656653/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p27_5 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p27_5_0

private theorem support_adv330B0Span2p27_5 : ∀ j, ((model_adv330B0Span2p27_5.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p27_5_0_valid : leaf_adv330B0Span2p27_5_0.Valid model_adv330B0Span2p27_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p27_5_0 (by decide +kernel)

private theorem valid_adv330B0Span2p27_5 : tree_adv330B0Span2p27_5.Valid model_adv330B0Span2p27_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p27_5_0_valid

theorem middlePrimal_replay_adv330B0Span2p27_5 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p27_5.orders model_adv330B0Span2p27_5.signs := by
    simpa only [model_adv330B0Span2p27_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p27_5.orders model_adv330B0Span2p27_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p27_5.orders model_adv330B0Span2p27_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p27_5.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p27_5.extra.eval (chartPoint p X)≤model_adv330B0Span2p27_5.extra.bound := by
    simp only [model_adv330B0Span2p27_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p27_5.signs i (model_adv330B0Span2p27_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p27_5 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p27_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p27_5 valid_adv330B0Span2p27_5
private def cap_adv330B0Span2p27_6_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p27_6_3_valid : cap_adv330B0Span2p27_6_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p27_6_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p27_6 : ChartReplay 64 78 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 894408888886763932551646698073542167547764289188629498407965309803460249642148885010279190104246259037227867154320989921020165041619222332819086155957223709785692722301216927706890536701088257374443084275646984892291352139621846543230056225786128306494693525179696587938155334427859973454358363515974670303957956692957821246963533317811983731452168453859117505988894609358079678396544309995187707170088173127835038579177125202730527765750805681059125108312978906410509110041127450692385362375480564411698065283175583366198575580551427379151329389040519944395316227898563846909726762711841749473246162236648756403646365353855339798669046803815158552624036958104452309638378349092620829806627873861702592967128209461677997792205418415322598329054543207311792835056255158505090536235427896744321215684029180998429452414840705564450812949481676151972659501940955760506443467486978336661932962893217266214464049266604269040591832728513752381771223975501514481894612444536146480266937162785045958832746983501145570935041451738123074792446244701731560100426559693586482922825992209664346515802464226712408571501123446214913056295229195556109994452353978879137307357796059904667147693508894905670490442242380146202128345829112375998435411948494790984363380829793015445277441156563123727766276683668302385158174757563599506820593810984469096645189382401191083226757775723070236743829443676121770011018652776880465352138581291675254324500474909902478533679008793148781372200969225534660979813562249832906580009772392497985455592873547739175239725819377063905996866493715613156589882602171751668408667324529305293198051761827968683673702438733463476758523350784591430406648237088566676072274308663741305458690362945826270469426366804282685589984636938468429957427253132194162026648665218693716009193573093150334868194329745647489170748713194348331098694172630949651749041668315466786779079151444768265594740175941661088713361878442177091179914149973750511857511014769881725753247248361440608604666995105589348997438031997750637885 j.val
  caps := ![cap_adv330B0Span2p27_0_0,cap_adv330B0Span2p27_0_2,cap_adv330B0Span2p27_0_7,cap_adv330B0Span2p27_6_3,cap_adv330B0Span2p27_2_0,cap_adv330B0Span2p27_0_8,cap_adv330B0Span2p27_0_9,cap_adv330B0Span2p27_0_1]
  extra := asRow 0 0

private def leaf_adv330B0Span2p27_6_0 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 352411934777860769559946606147717228878646322862103510666812147421733253997594463997056791938957830180108656656565318774835257981214392682585904203337672944776914459817583248733691584599646566854309926941529931115119758652099610995379328222658816 (-2070725200147353326523/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_1 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 392291766285032236521007137453841094004105305508388389894245249725862019237483226941791435679376811304178025759664387398234416460538474626736319387801349101072626215345193117998164662093626196020301477529604087701118419470533815602656261284012288 (-1040118160652879739/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_2 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 702173359147002478335039407151937967348029175532409978571380367281333930672256894066523648411150862628031102500596213899046872936551598287539156988288360588353803927779331606745870442948002612370491688092126642079444685500749802639140530357133568 (-1017015924765227396223/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_3 : ReplayLeaf 78 8 := (decodeReplayLeaf 15 361514429406751042930682354294487251177311168890276082542811764540618728545324868737615448678720074978080324772328318374599430340593759028042270432855183568591686060473988577604141651256082172795183198749051480881957071396175241472 (-2082911352148401354867/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_4 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1048175403863363292756439452759596406618259779747572523438654238058398568387271363845893642705509892274975036053110980167699859622232798882594596144522722619658611879536904811533974187878054156653163300639266541253326941072014848104346274302206081 (-65529423990900207291/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_5 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 865134656922692913277249241673966593598267266779716464248977656774922119716934864532357462062483084943407894065176427179896535742003268498251888170146909961130710866859327006951103255881490450228464557040878512885740386038967847509567362037874945 (-260883677290976638899/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_6 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 2922650816920510170697112648548373304302505564569635379407318799255870795976110712443092884139075121310379967451089580149142807300469740099548998128111566050093482160809371836850439369843825061472416528859677867392587006280202719690224228037198085 (-2076922468158686667/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_7 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1687072483049384133290033870140318120576141395941362478962974113296891536873676985668834121312435816485076184611018510683208358209068324946982876219209431155265784163967310541165067193989249232961872980813009713737030843745870741127042612584415491 (-2044173008495604063/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_8 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1097656603121391665398288857365225460537138218232154264089441581623724624209688721142777856241522864455240912340373586631155218520638393650234332781679354409432578659341425012585337719612181113149775647604048147906590143777384963832058855955792131 (-2096964153552688273833/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_9 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1453479695407854911603086491318509938191954671896434763859263962871729991663644632180758245915883945433484814681596493411171154819780702132982782960402496170936672422200001152054665915679261986828902827976221886198972488938177692712585554312339589 (-524073002620350691497/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_10 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 3001262852138319807665650559047084815617801550079097879118384246002860224632965481343392935575566860743312902455491550295000514859878804515062321301130841303528219437015726749717649187707738555458600392686181879922608867898175609504462264725291138 (-260899321850655111/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_11 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 2455940077196480836514443192634721621632101237222698966642884752435906199332587582257179668301210966876309994621847357474351656140785385995047773221677483846696104954469149352270443301138622057938497644419673277555072836682662872954516271838429701 (-511275426453129669/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_12 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 2034900261373785416657501842694570980208960095830290744198741116402155693171059402685826241393637199266789489513092100364480689431875511889884166415041896248378175246150888171212049171488912148327952269681645638252053061077288915556034031277216261 (-5185276946137991637/1250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_6_13 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1080386758303409493813453912972411466134992849133170902519110059754499110791978904643899825210671298120725042495131614887163217989386861672681217655093926794292344576975107134751216700653921422842465202290241971040446132919565295967756496740188677 (-2066773086666842132919/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p27_6 : ChartTree 78 8 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv330B0Span2p27_6_0)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv330B0Span2p27_6_1)
              (.leaf leaf_adv330B0Span2p27_6_2))
            (.leaf leaf_adv330B0Span2p27_6_3)))
        (.leaf leaf_adv330B0Span2p27_6_4))
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.leaf leaf_adv330B0Span2p27_6_5)
            (.leaf leaf_adv330B0Span2p27_6_6))
          (.leaf leaf_adv330B0Span2p27_6_7))
        (.leaf leaf_adv330B0Span2p27_6_8)))
    (.split 1 false
      (.leaf leaf_adv330B0Span2p27_6_9)
      (.split 2 false
        (.split 2 true
          (.leaf leaf_adv330B0Span2p27_6_10)
          (.leaf leaf_adv330B0Span2p27_6_11))
        (.split 2 true
          (.leaf leaf_adv330B0Span2p27_6_12)
          (.leaf leaf_adv330B0Span2p27_6_13))))

private theorem support_adv330B0Span2p27_6 : ∀ j, ((model_adv330B0Span2p27_6.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p27_6_0_valid : leaf_adv330B0Span2p27_6_0.Valid model_adv330B0Span2p27_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p27_6_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_1_valid : leaf_adv330B0Span2p27_6_1.Valid model_adv330B0Span2p27_6 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_adv330B0Span2p27_6_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_2_valid : leaf_adv330B0Span2p27_6_2.Valid model_adv330B0Span2p27_6 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_adv330B0Span2p27_6_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_3_valid : leaf_adv330B0Span2p27_6_3.Valid model_adv330B0Span2p27_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv330B0Span2p27_6_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_4_valid : leaf_adv330B0Span2p27_6_4.Valid model_adv330B0Span2p27_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p27_6_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_5_valid : leaf_adv330B0Span2p27_6_5.Valid model_adv330B0Span2p27_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false) leaf_adv330B0Span2p27_6_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_6_valid : leaf_adv330B0Span2p27_6_6.Valid model_adv330B0Span2p27_6 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p27_6_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_7_valid : leaf_adv330B0Span2p27_6_7.Valid model_adv330B0Span2p27_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p27_6_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_8_valid : leaf_adv330B0Span2p27_6_8.Valid model_adv330B0Span2p27_6 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv330B0Span2p27_6_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_9_valid : leaf_adv330B0Span2p27_6_9.Valid model_adv330B0Span2p27_6 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_adv330B0Span2p27_6_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_10_valid : leaf_adv330B0Span2p27_6_10.Valid model_adv330B0Span2p27_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_adv330B0Span2p27_6_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_11_valid : leaf_adv330B0Span2p27_6_11.Valid model_adv330B0Span2p27_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_adv330B0Span2p27_6_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_12_valid : leaf_adv330B0Span2p27_6_12.Valid model_adv330B0Span2p27_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p27_6_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_6_13_valid : leaf_adv330B0Span2p27_6_13.Valid model_adv330B0Span2p27_6 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_adv330B0Span2p27_6_13 (by decide +kernel)

private theorem valid_adv330B0Span2p27_6 : tree_adv330B0Span2p27_6.Valid model_adv330B0Span2p27_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p27_6_0_valid,⟨⟨leaf_adv330B0Span2p27_6_1_valid,leaf_adv330B0Span2p27_6_2_valid⟩,leaf_adv330B0Span2p27_6_3_valid⟩⟩,leaf_adv330B0Span2p27_6_4_valid⟩,⟨⟨⟨leaf_adv330B0Span2p27_6_5_valid,leaf_adv330B0Span2p27_6_6_valid⟩,leaf_adv330B0Span2p27_6_7_valid⟩,leaf_adv330B0Span2p27_6_8_valid⟩⟩,⟨leaf_adv330B0Span2p27_6_9_valid,⟨⟨leaf_adv330B0Span2p27_6_10_valid,leaf_adv330B0Span2p27_6_11_valid⟩,⟨leaf_adv330B0Span2p27_6_12_valid,leaf_adv330B0Span2p27_6_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p27_6 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p27_6.orders model_adv330B0Span2p27_6.signs := by
    simpa only [model_adv330B0Span2p27_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p27_6.orders model_adv330B0Span2p27_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p27_6.orders model_adv330B0Span2p27_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p27_6.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p27_0_0_valid
    · exact cap_adv330B0Span2p27_0_2_valid
    · exact cap_adv330B0Span2p27_0_7_valid
    · exact cap_adv330B0Span2p27_6_3_valid
    · exact cap_adv330B0Span2p27_2_0_valid
    · exact cap_adv330B0Span2p27_0_8_valid
    · exact cap_adv330B0Span2p27_0_9_valid
    · exact cap_adv330B0Span2p27_0_1_valid
  have hExtra : model_adv330B0Span2p27_6.extra.eval (chartPoint p X)≤model_adv330B0Span2p27_6.extra.bound := by
    simp only [model_adv330B0Span2p27_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p27_6.signs i (model_adv330B0Span2p27_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p27_6 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p27_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p27_6 valid_adv330B0Span2p27_6
private def model_adv330B0Span2p27_7 : ChartReplay 64 29 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3017678520119582396800581411914533051267563930393083090040833411487334986647780686282322397088688285077902868355206916915419591119390290940574258470507472255103028555427841839045056379341812006885220471041630199074204251203027381102315920909412676172141410449879273865351482589010395448501678500441846727426952173420757837277927189532792652838392361428322929158981569359714985061687398538191531277611900943705568167082413722888340392707910078207585624462415247068087129132271252447378041586401231550954618243134230650695386148600250488604899134860967977828251046945688542877289685439578288515407349837041459643441117434381415597296710392926608513338478377415971073046146059376025305884138041666771739680378058061627064638433462267278493985738341960737 j.val
  caps := ![cap_adv330B0Span2p27_0_0,cap_adv330B0Span2p27_0_2,cap_adv330B0Span2p27_0_9,cap_adv330B0Span2p27_0_1]
  extra := asRow 0 0

private def leaf_adv330B0Span2p27_7_0 : ReplayLeaf 29 4 := (decodeReplayLeaf 16 1060429365058868566344357486694073851747047875294755378482566919487657883154141917481082979055036955804837392783130486205364273976742983496912533400209417116179575694953954187594200538504655362379861051186933309075599970672496209767353562752516352 (-516720698259913427331/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_7_1 : ReplayLeaf 29 4 := (decodeReplayLeaf 16 467147104683992503397096476941899066313053268269097313460592461898459727382486368522657813350312995792562012586493447120649990286867311133656396379539393085080530497753967671980734129158756273862150891739311140131063786402368113061015304059420802 (-519351857308392597399/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_7_2 : ReplayLeaf 29 4 := (decodeReplayLeaf 16 365112705034231545361959723861666485499671536977384250536381745714123319596433917099573381207378680723046451880166241944729032294949247529181732254788688317701294507423571354483833806421057214386359108463906860274666319590261875282190530059079810 (-2089737181966768931421/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_7_3 : ReplayLeaf 29 4 := (decodeReplayLeaf 16 336845897882136250516663915700980028476903514146893908368225644900546802500535360424263108217472877143859935622382770233415633085881256345521975462931228952241512747691214978592696243763207125450862065256583273955495072345513265614606968157274369 (-2074941659747755950309/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_7_4 : ReplayLeaf 29 4 := (decodeReplayLeaf 16 3638460759755868845733530110269869117949477780884746816204058214342841254737943267188819025848064961696459071954752228127569309495368979669844952619920361209880126441950822577530068713962638466415762161590260082642114543881520090118894146959597698 (-2095329825835718487/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p27_7_5 : ReplayLeaf 29 4 := (decodeReplayLeaf 16 3631634327886344818078861975427534112344679328600950801915486821698168711254789043071062341115623821532345451026687107822287290451838361858038238894620580372847386042170732643026309509659415270581641225923662596918762814655643507512090081660182658 (-2091398619120836421/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p27_7 : ChartTree 29 4 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p27_7_0)
          (.leaf leaf_adv330B0Span2p27_7_1))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p27_7_2)
          (.leaf leaf_adv330B0Span2p27_7_3)))
      (.leaf leaf_adv330B0Span2p27_7_4))
    (.leaf leaf_adv330B0Span2p27_7_5)

private theorem support_adv330B0Span2p27_7 : ∀ j, ((model_adv330B0Span2p27_7.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p27_7_0_valid : leaf_adv330B0Span2p27_7_0.Valid model_adv330B0Span2p27_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p27_7_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_7_1_valid : leaf_adv330B0Span2p27_7_1.Valid model_adv330B0Span2p27_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p27_7_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_7_2_valid : leaf_adv330B0Span2p27_7_2.Valid model_adv330B0Span2p27_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p27_7_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_7_3_valid : leaf_adv330B0Span2p27_7_3.Valid model_adv330B0Span2p27_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p27_7_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_7_4_valid : leaf_adv330B0Span2p27_7_4.Valid model_adv330B0Span2p27_7 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_7) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p27_7_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p27_7_5_valid : leaf_adv330B0Span2p27_7_5.Valid model_adv330B0Span2p27_7 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p27_7) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p27_7_5 (by decide +kernel)

private theorem valid_adv330B0Span2p27_7 : tree_adv330B0Span2p27_7.Valid model_adv330B0Span2p27_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p27_7_0_valid,leaf_adv330B0Span2p27_7_1_valid⟩,⟨leaf_adv330B0Span2p27_7_2_valid,leaf_adv330B0Span2p27_7_3_valid⟩⟩,leaf_adv330B0Span2p27_7_4_valid⟩,leaf_adv330B0Span2p27_7_5_valid⟩

theorem middlePrimal_replay_adv330B0Span2p27_7 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p27_7.orders model_adv330B0Span2p27_7.signs := by
    simpa only [model_adv330B0Span2p27_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p27_7.orders model_adv330B0Span2p27_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p27_7.orders model_adv330B0Span2p27_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p27_7.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p27_0_0_valid
    · exact cap_adv330B0Span2p27_0_2_valid
    · exact cap_adv330B0Span2p27_0_9_valid
    · exact cap_adv330B0Span2p27_0_1_valid
  have hExtra : model_adv330B0Span2p27_7.extra.eval (chartPoint p X)≤model_adv330B0Span2p27_7.extra.bound := by
    simp only [model_adv330B0Span2p27_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p27_7.signs i (model_adv330B0Span2p27_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p27_7 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p27_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p27_7 valid_adv330B0Span2p27_7
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p27_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p27_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p27_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p27_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p27_4 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p27_5 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p27_6 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p27_7 p ha hb X h

#print axioms solution
