-- Prove2me | solution 1 for Hlawka330.advB0Span2p61
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:15:07.206246+00:00
-- url     : https://prove2.me/submissions/e3d8108c-7480-41db-bc2f-819a8c3a39a1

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
private def cap_adv330B0Span2p61_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p61_0_0_valid : cap_adv330B0Span2p61_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p61_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p61_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p61_0_1_valid : cap_adv330B0Span2p61_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p61_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p61_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p61_0_2_valid : cap_adv330B0Span2p61_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p61_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p61_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p61_0_3_valid : cap_adv330B0Span2p61_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p61_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p61_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p61_0_4_valid : cap_adv330B0Span2p61_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p61_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p61_0 : ChartReplay 64 25 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 86392303051416705932933697060452751953814722082023743694414656767171133585816947929078392480500620919095822912854805742455609861263863310993344344553604923669039827148436741816883188844554338206411184405289273431363481406761870460696659420010519494583621031242605587486349876010352130238384101573023580015563995894548992544021132349819160323262175064225938880118588243209052893267256827326567336418840032355170317844337693634400886591129732360727907067837467228791174157644770511967354564011514429532233788916281337607173700948810990483451079805112036089538070755373756380362465361902038723324027905603858890837702289346152639543978370893518529912 j.val
  caps := ![cap_adv330B0Span2p61_0_0,cap_adv330B0Span2p61_0_1,cap_adv330B0Span2p61_0_2,cap_adv330B0Span2p61_0_3,cap_adv330B0Span2p61_0_4]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_0_0 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 2359315260536982437977594354147985191101049482637112017886132552442706426193199100381091175528495787680519609899509316017709347899719012347317535318595718211193660684026489066806652765454342798584290128798699084333238521821594998347801854695964801 (-1037220386979562912023/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_0_1 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 2625178086354953316429261745447214461788042226399748786711422695394511779168927571009586638498354138951596243569006556508684219298382980761296708453197279630419826497048277005497702409811257553958825981608980461861013340082928647676356181757173889 (-2046329062784839827243/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_0_2 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 2021014355739695236309443918671522095982535089258940648364523190214116432418203819443468087551668594686600171315734323916907452119100559978996974586079568560525107339739616260862984229206957418587650283965824799301399250754099775884910848142704896 (-2095894552551807795261/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_0_3 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 2607796031356592032955152570901254659195048746907576827665655837920227586504242475216241273373524559910990623226374558364448975082379398873726452958279274894370608528950876298499072668726300458349170910507680575436939027899724793277641210807107844 (-261047623626224536017/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_0_4 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 2047398256269375170305068626441810712701819269784702846907104259431478390805013247163643255408820275993553839757646885612389489736444922517895910755738350135009650202438623210623865429132066163398983000942139721311845261999470499619968816330727684 (-518452675769987966817/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_0_5 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 1853097941832433783409547824602895013957319231612740076569817059892152634455948139414368760370034388114156897004644238780694791824440315546531434676662859626485887299606759172004338157253701962556759895800856818863582178061426020763194830504370434 (-128214113312451078363/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_0_6 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 1929175923190298330130456204857553926200356601695421522326546052974652456619903400582090227262216733457490501874837764697466430689545202158171491257653424547579108015224236971541684484895299393025227563702295048885812886772648002160424889518776579 (-1041712882062366968331/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_0 : ChartTree 25 5 :=
  .split 0 false
    (.split 1 false
      (.leaf leaf_adv330B0Span2p61_0_0)
      (.split 1 true
        (.leaf leaf_adv330B0Span2p61_0_1)
        (.leaf leaf_adv330B0Span2p61_0_2)))
    (.split 1 false
      (.leaf leaf_adv330B0Span2p61_0_3)
      (.split 1 true
        (.leaf leaf_adv330B0Span2p61_0_4)
        (.split 0 true
          (.leaf leaf_adv330B0Span2p61_0_5)
          (.leaf leaf_adv330B0Span2p61_0_6))))

private theorem support_adv330B0Span2p61_0 : ∀ j, ((model_adv330B0Span2p61_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_0_0_valid : leaf_adv330B0Span2p61_0_0.Valid model_adv330B0Span2p61_0 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p61_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_0_1_valid : leaf_adv330B0Span2p61_0_1.Valid model_adv330B0Span2p61_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p61_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_0_2_valid : leaf_adv330B0Span2p61_0_2.Valid model_adv330B0Span2p61_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true) leaf_adv330B0Span2p61_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_0_3_valid : leaf_adv330B0Span2p61_0_3.Valid model_adv330B0Span2p61_0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) leaf_adv330B0Span2p61_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_0_4_valid : leaf_adv330B0Span2p61_0_4.Valid model_adv330B0Span2p61_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p61_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_0_5_valid : leaf_adv330B0Span2p61_0_5.Valid model_adv330B0Span2p61_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_adv330B0Span2p61_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_0_6_valid : leaf_adv330B0Span2p61_0_6.Valid model_adv330B0Span2p61_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span2p61_0_6 (by decide +kernel)

private theorem valid_adv330B0Span2p61_0 : tree_adv330B0Span2p61_0.Valid model_adv330B0Span2p61_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p61_0_0_valid,⟨leaf_adv330B0Span2p61_0_1_valid,leaf_adv330B0Span2p61_0_2_valid⟩⟩,⟨leaf_adv330B0Span2p61_0_3_valid,⟨leaf_adv330B0Span2p61_0_4_valid,⟨leaf_adv330B0Span2p61_0_5_valid,leaf_adv330B0Span2p61_0_6_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p61_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_0.orders model_adv330B0Span2p61_0.signs := by
    simpa only [model_adv330B0Span2p61_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_0.orders model_adv330B0Span2p61_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_0.orders model_adv330B0Span2p61_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p61_0_0_valid
    · exact cap_adv330B0Span2p61_0_1_valid
    · exact cap_adv330B0Span2p61_0_2_valid
    · exact cap_adv330B0Span2p61_0_3_valid
    · exact cap_adv330B0Span2p61_0_4_valid
  have hExtra : model_adv330B0Span2p61_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_0.extra.bound := by
    simp only [model_adv330B0Span2p61_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_0.signs i (model_adv330B0Span2p61_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_0 valid_adv330B0Span2p61_0
private def cap_adv330B0Span2p61_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p61_1_0_valid : cap_adv330B0Span2p61_1_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p61_1_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p61_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p61_1_2_valid : cap_adv330B0Span2p61_1_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p61_1_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p61_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p61_1_6_valid : cap_adv330B0Span2p61_1_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p61_1_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p61_1_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p61_1_7_valid : cap_adv330B0Span2p61_1_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p61_1_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p61_1 : ChartReplay 64 28 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 36530291406293505010843161632583635089031931778144237211232379110368245674392415217818922911020253726768013210673581197945753708852080056292048717027153515416960181227381941411026321580816543403817092652970988488585581537260128060279644253585691656255179678729039473883954889011401742046535960999667013869849418447798182620635715191058163871326207949568358555212008893906924446278558279291012573480875884305557521289222073535481067009435558023673175659976711467468102002243557023990534588213287092307489747234272138095543368620666315595395949643026954045017530321708226990241967184973897622991508484173952637197131920314151546856996189246092028013150216602018097059923990791246946537583817981735772758471957710468988630190014 j.val
  caps := ![cap_adv330B0Span2p61_1_0,cap_adv330B0Span2p61_0_0,cap_adv330B0Span2p61_1_2,cap_adv330B0Span2p61_0_4,cap_adv330B0Span2p61_0_2,cap_adv330B0Span2p61_0_3,cap_adv330B0Span2p61_1_6,cap_adv330B0Span2p61_1_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_1_0 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 2559296801411531506699848909686888316371126438013983800958077089871830385450886754875474331936286797952604375242487230101555749150209035157511377048204281421677993955760132286008969722235032493668912310539483034640888891036916236601133582492106883 (-2077878018894343955511/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_1_1 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 2934461016546121757899012122238095068414440683625374371660556667720230031349082871677625817545698784752043395015722000932276144605942857718309850365119971410184002600939025357252663464719998775915189275000351619223903743727837160376306143280136450 (-1048365739869950277729/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_1_2 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 3491426274922425429124010643793658013172066593389628148228611862167136153537751931608922512878441201179398477956870434295897297906133356909092404020480496432810050539078812540715558924661366926839915599708403140251065256660639711086268874214453379 (-16085240935106708769/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_1_3 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 2307230488159158980567251429884233636456406221600956345433526149218385306904062861033755166515674547623894034740643705575792619236035984027496041405521629000259812460756658895557451283921503259278429273648973635366832555715759957256980299862175877 (-82949370121904611167/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_1_4 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 2145970836410422698373973163592330070467512683123453926759372673582418750750723559628704191048804281153704636847305455184732551285339763220270359742592714649979594242238155680390576794170013548354830462240978260119940033914140352438016296152105089 (-2091721556293416980931/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_1_5 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 2337769916120955217857335748009732787310454956252496781959534774087436009671164152492187258766631290214797534830870936177347053676290963806978565397502425059618794237103639658531261962608531304071941101006044754412619505504341737874969022444740739 (-82113738740760038019/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_1_6 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 1585049700331017846214852875621628476073366630435035551729898177930453791806712951616663273202650217422273572283489105273394919230184429536333679843149800541537461710580160329300204895938062514862050851435756536661871325650952839120348817420574981 (-16711886154754722561/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_1_7 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 2298167640714552468918133433847487615687940940050310984803981688386733208335015092470769547671379543293567475054630474639004226057385831438428401630437941248185177132819108337713105727208776482271150702287881152508583447314691532370996633676578952 (-260639628424162608987/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_1_8 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 2140032214196933555840821172938680748747138927146890506828783801340260056052252436087572209877837242140258838609499682047810862889426676340112069522457830105650433895252474066988099466422318813134794710542372808568418220746046940127190234680336522 (-2069222508180666864999/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p61_1_9 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 1731256726248431943704195506407297603524628707749093507258869544900769555990379825063912518110676516406061398205414227312563387612501084170188255916876313481294138914625267348616588981657509588838696623000478247900996455951545870229092425291493893 (-2079709414328989738827/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_1 : ChartTree 28 8 :=
  .split 1 false
    (.split 0 true
      (.leaf leaf_adv330B0Span2p61_1_0)
      (.split 2 false
        (.leaf leaf_adv330B0Span2p61_1_1)
        (.leaf leaf_adv330B0Span2p61_1_2)))
    (.split 1 true
      (.leaf leaf_adv330B0Span2p61_1_3)
      (.split 2 true
        (.split 2 false
          (.split 0 false
            (.leaf leaf_adv330B0Span2p61_1_4)
            (.split 0 true
              (.leaf leaf_adv330B0Span2p61_1_5)
              (.leaf leaf_adv330B0Span2p61_1_6)))
          (.leaf leaf_adv330B0Span2p61_1_7))
        (.split 2 false
          (.leaf leaf_adv330B0Span2p61_1_8)
          (.leaf leaf_adv330B0Span2p61_1_9))))

private theorem support_adv330B0Span2p61_1 : ∀ j, ((model_adv330B0Span2p61_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_1_0_valid : leaf_adv330B0Span2p61_1_0.Valid model_adv330B0Span2p61_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false) leaf_adv330B0Span2p61_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_1_1_valid : leaf_adv330B0Span2p61_1_1.Valid model_adv330B0Span2p61_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_adv330B0Span2p61_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_1_2_valid : leaf_adv330B0Span2p61_1_2.Valid model_adv330B0Span2p61_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_adv330B0Span2p61_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_1_3_valid : leaf_adv330B0Span2p61_1_3.Valid model_adv330B0Span2p61_1 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p61_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_1_4_valid : leaf_adv330B0Span2p61_1_4.Valid model_adv330B0Span2p61_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv330B0Span2p61_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_1_5_valid : leaf_adv330B0Span2p61_1_5.Valid model_adv330B0Span2p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv330B0Span2p61_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_1_6_valid : leaf_adv330B0Span2p61_1_6.Valid model_adv330B0Span2p61_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 0 true true) leaf_adv330B0Span2p61_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_1_7_valid : leaf_adv330B0Span2p61_1_7.Valid model_adv330B0Span2p61_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p61_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_1_8_valid : leaf_adv330B0Span2p61_1_8.Valid model_adv330B0Span2p61_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 2 false false) leaf_adv330B0Span2p61_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p61_1_9_valid : leaf_adv330B0Span2p61_1_9.Valid model_adv330B0Span2p61_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 2 false true) leaf_adv330B0Span2p61_1_9 (by decide +kernel)

private theorem valid_adv330B0Span2p61_1 : tree_adv330B0Span2p61_1.Valid model_adv330B0Span2p61_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p61_1_0_valid,⟨leaf_adv330B0Span2p61_1_1_valid,leaf_adv330B0Span2p61_1_2_valid⟩⟩,⟨leaf_adv330B0Span2p61_1_3_valid,⟨⟨⟨leaf_adv330B0Span2p61_1_4_valid,⟨leaf_adv330B0Span2p61_1_5_valid,leaf_adv330B0Span2p61_1_6_valid⟩⟩,leaf_adv330B0Span2p61_1_7_valid⟩,⟨leaf_adv330B0Span2p61_1_8_valid,leaf_adv330B0Span2p61_1_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p61_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_1.orders model_adv330B0Span2p61_1.signs := by
    simpa only [model_adv330B0Span2p61_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_1.orders model_adv330B0Span2p61_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_1.orders model_adv330B0Span2p61_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p61_1_0_valid
    · exact cap_adv330B0Span2p61_0_0_valid
    · exact cap_adv330B0Span2p61_1_2_valid
    · exact cap_adv330B0Span2p61_0_4_valid
    · exact cap_adv330B0Span2p61_0_2_valid
    · exact cap_adv330B0Span2p61_0_3_valid
    · exact cap_adv330B0Span2p61_1_6_valid
    · exact cap_adv330B0Span2p61_1_7_valid
  have hExtra : model_adv330B0Span2p61_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_1.extra.bound := by
    simp only [model_adv330B0Span2p61_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_1.signs i (model_adv330B0Span2p61_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_1 valid_adv330B0Span2p61_1

private def model_adv330B0Span2p61_2 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_2_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 14 161117396361981274674070381839340960946734190954340393745321901465594552932805695397451257103862431286606671841219867594970748084217209743455581702408020146931854468180483282709066126477513305677601317697060976381953 (-491251889777986325433/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_2 : ChartTree 1 0 :=
  .leaf leaf_adv330B0Span2p61_2_0

private theorem support_adv330B0Span2p61_2 : ∀ j, ((model_adv330B0Span2p61_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_2_0_valid : leaf_adv330B0Span2p61_2_0.Valid model_adv330B0Span2p61_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_2_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_2 : tree_adv330B0Span2p61_2.Valid model_adv330B0Span2p61_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_2_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_2.orders model_adv330B0Span2p61_2.signs := by
    simpa only [model_adv330B0Span2p61_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_2.orders model_adv330B0Span2p61_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_2.orders model_adv330B0Span2p61_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_2.extra.bound := by
    simp only [model_adv330B0Span2p61_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_2.signs i (model_adv330B0Span2p61_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_2 valid_adv330B0Span2p61_2

private def model_adv330B0Span2p61_3 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_3_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 152695995836374294318362172491472229743789062653720683992956224784828150758159868195236015873541818222001377980390088852418648854419602886070743085203408696041421716482480819509136935646939509837901217358620518948898 (-1965007503703403733/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_3 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p61_3_0

private theorem support_adv330B0Span2p61_3 : ∀ j, ((model_adv330B0Span2p61_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_3_0_valid : leaf_adv330B0Span2p61_3_0.Valid model_adv330B0Span2p61_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_3_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_3 : tree_adv330B0Span2p61_3.Valid model_adv330B0Span2p61_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_3_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_3.orders model_adv330B0Span2p61_3.signs := by
    simpa only [model_adv330B0Span2p61_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_3.orders model_adv330B0Span2p61_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_3.orders model_adv330B0Span2p61_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_3.extra.bound := by
    simp only [model_adv330B0Span2p61_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_3.signs i (model_adv330B0Span2p61_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_3 valid_adv330B0Span2p61_3

private def model_adv330B0Span2p61_4 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 465051920047410834546274107875424293795399091401836879910464362097076240511709456228073821122055667249298010061245847849951335200801923433916646269614388343236496590880288445754648299553181443119318071141674403798159381039452692480 (-1867005057039846387/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_4 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p61_4_0

private theorem support_adv330B0Span2p61_4 : ∀ j, ((model_adv330B0Span2p61_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_4_0_valid : leaf_adv330B0Span2p61_4_0.Valid model_adv330B0Span2p61_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_4_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_4 : tree_adv330B0Span2p61_4.Valid model_adv330B0Span2p61_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_4_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_4.orders model_adv330B0Span2p61_4.signs := by
    simpa only [model_adv330B0Span2p61_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_4.orders model_adv330B0Span2p61_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_4.orders model_adv330B0Span2p61_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_4.extra.bound := by
    simp only [model_adv330B0Span2p61_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_4.signs i (model_adv330B0Span2p61_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_4 valid_adv330B0Span2p61_4

private def model_adv330B0Span2p61_5 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1952464145925651081517874086108655163622243400181938786585298959836274079958922184393952415907370288757199565806265592927449325450734621257133847113318400354802903710091381472464280156740144383455364365901628028126375417986583465032856744888250368 (-115367182507930457847/31250000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_5 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p61_5_0

private theorem support_adv330B0Span2p61_5 : ∀ j, ((model_adv330B0Span2p61_5.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_5_0_valid : leaf_adv330B0Span2p61_5_0.Valid model_adv330B0Span2p61_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_5_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_5 : tree_adv330B0Span2p61_5.Valid model_adv330B0Span2p61_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_5_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_5 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_5.orders model_adv330B0Span2p61_5.signs := by
    simpa only [model_adv330B0Span2p61_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_5.orders model_adv330B0Span2p61_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_5.orders model_adv330B0Span2p61_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_5.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_5.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_5.extra.bound := by
    simp only [model_adv330B0Span2p61_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_5.signs i (model_adv330B0Span2p61_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_5 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_5 valid_adv330B0Span2p61_5

private def model_adv330B0Span2p61_6 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 108722317378374531686608043686445613324816960520724596642173206255080556221768 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_6_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 600467984334413846079845546933333690455883914900032499856012676349042491690045680225478853936550586075167183721808843116233176602112689229343688826508029294933714155272504301107787041987486071395447200979294984804410721149695338519871335648776192 (-2081318617113317107701/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_6 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p61_6_0

private theorem support_adv330B0Span2p61_6 : ∀ j, ((model_adv330B0Span2p61_6.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_6_0_valid : leaf_adv330B0Span2p61_6_0.Valid model_adv330B0Span2p61_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_6) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_6_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_6 : tree_adv330B0Span2p61_6.Valid model_adv330B0Span2p61_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_6_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_6 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_6.orders model_adv330B0Span2p61_6.signs := by
    simpa only [model_adv330B0Span2p61_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_6.orders model_adv330B0Span2p61_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_6.orders model_adv330B0Span2p61_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_6.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_6.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_6.extra.bound := by
    simp only [model_adv330B0Span2p61_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_6.signs i (model_adv330B0Span2p61_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_6 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_6 valid_adv330B0Span2p61_6

private def model_adv330B0Span2p61_7 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1701226358537347759344762623562413128941286098214204 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_7_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 8 24834585862462616336532465315676078919043917314862507681600185364209939415871509679780648904370833451083328231526588534784 (-2032467961106833779/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_7 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p61_7_0

private theorem support_adv330B0Span2p61_7 : ∀ j, ((model_adv330B0Span2p61_7.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_7_0_valid : leaf_adv330B0Span2p61_7_0.Valid model_adv330B0Span2p61_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_7) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_7_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_7 : tree_adv330B0Span2p61_7.Valid model_adv330B0Span2p61_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_7_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_7 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_7.orders model_adv330B0Span2p61_7.signs := by
    simpa only [model_adv330B0Span2p61_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_7.orders model_adv330B0Span2p61_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_7.orders model_adv330B0Span2p61_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_7.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_7.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_7.extra.bound := by
    simp only [model_adv330B0Span2p61_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_7.signs i (model_adv330B0Span2p61_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_7 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_7 valid_adv330B0Span2p61_7

private def model_adv330B0Span2p61_8 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_8_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2221163664899253399325326625505607940261788212091888943293159179299329192020671549889525484731283498653495410316975675608988574271144429804173460719477626549543924849178865292401493995503690581734106200073614172409755860207277746739322884391546880 (-235734300464543065581/62500000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_8 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p61_8_0

private theorem support_adv330B0Span2p61_8 : ∀ j, ((model_adv330B0Span2p61_8.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_8_0_valid : leaf_adv330B0Span2p61_8_0.Valid model_adv330B0Span2p61_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_8_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_8 : tree_adv330B0Span2p61_8.Valid model_adv330B0Span2p61_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_8_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_8 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_8.orders model_adv330B0Span2p61_8.signs := by
    simpa only [model_adv330B0Span2p61_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_8.orders model_adv330B0Span2p61_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_8.orders model_adv330B0Span2p61_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_8.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_8.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_8.extra.bound := by
    simp only [model_adv330B0Span2p61_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_8.signs i (model_adv330B0Span2p61_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_8 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_8 valid_adv330B0Span2p61_8

private def model_adv330B0Span2p61_9 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_9_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2237681326432889041985209639633114651012214153746885539986346290423500445013397553116899932319648460803211765014794988201483083893662723805411258970576835204292559664859187366058011927379831543847299551913412323902224503922340331956898433221861376 (-2061129809522473887183/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_9 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p61_9_0

private theorem support_adv330B0Span2p61_9 : ∀ j, ((model_adv330B0Span2p61_9.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_9_0_valid : leaf_adv330B0Span2p61_9_0.Valid model_adv330B0Span2p61_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_9) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_9_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_9 : tree_adv330B0Span2p61_9.Valid model_adv330B0Span2p61_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_9_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_9 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_9.orders model_adv330B0Span2p61_9.signs := by
    simpa only [model_adv330B0Span2p61_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_9.orders model_adv330B0Span2p61_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_9.orders model_adv330B0Span2p61_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_9.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_9.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_9.extra.bound := by
    simp only [model_adv330B0Span2p61_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_9.signs i (model_adv330B0Span2p61_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_9 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_9 valid_adv330B0Span2p61_9

private def model_adv330B0Span2p61_10 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_10_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29491611312583478308571666300036515241460814812135327635612282117065965495061914891403025226450728342576637201136465445651360195881529339561984461715967235395161796671446250490183811541483823092338688 (-1956243943214078613/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_10 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p61_10_0

private theorem support_adv330B0Span2p61_10 : ∀ j, ((model_adv330B0Span2p61_10.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_10_0_valid : leaf_adv330B0Span2p61_10_0.Valid model_adv330B0Span2p61_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_10) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_10_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_10 : tree_adv330B0Span2p61_10.Valid model_adv330B0Span2p61_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_10_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_10 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_10.orders model_adv330B0Span2p61_10.signs := by
    simpa only [model_adv330B0Span2p61_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_10.orders model_adv330B0Span2p61_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_10.orders model_adv330B0Span2p61_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_10.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_10.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_10.extra.bound := by
    simp only [model_adv330B0Span2p61_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_10.signs i (model_adv330B0Span2p61_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_10 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_10 valid_adv330B0Span2p61_10

private def model_adv330B0Span2p61_11 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2084460136757966764569401837970528780885953559207356 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_11_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 12 550003170401980606264304681857483209259107496934085140417962834070666570893013295671956621536774741025384124851397301611277189350648963076652064699168268837567239703102724782487932928 (-2064685139165793021/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_11 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p61_11_0

private theorem support_adv330B0Span2p61_11 : ∀ j, ((model_adv330B0Span2p61_11.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_11_0_valid : leaf_adv330B0Span2p61_11_0.Valid model_adv330B0Span2p61_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_11) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_11_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_11 : tree_adv330B0Span2p61_11.Valid model_adv330B0Span2p61_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_11_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_11 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_11.orders model_adv330B0Span2p61_11.signs := by
    simpa only [model_adv330B0Span2p61_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_11.orders model_adv330B0Span2p61_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_11.orders model_adv330B0Span2p61_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_11.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_11.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_11.extra.bound := by
    simp only [model_adv330B0Span2p61_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_11.signs i (model_adv330B0Span2p61_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_11 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_11 valid_adv330B0Span2p61_11

private def model_adv330B0Span2p61_12 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_12_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 728609976595827147405475955248640687465250335974040791493505563170792072872678207376734675022611932234154558994181530424893280712154867592834598166408891045567450839968527078863936442946165521985643166533220059491781439283302133794 (-1889685780116957933823/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_12 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p61_12_0

private theorem support_adv330B0Span2p61_12 : ∀ j, ((model_adv330B0Span2p61_12.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_12_0_valid : leaf_adv330B0Span2p61_12_0.Valid model_adv330B0Span2p61_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_12) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_12_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_12 : tree_adv330B0Span2p61_12.Valid model_adv330B0Span2p61_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_12_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_12 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_12.orders model_adv330B0Span2p61_12.signs := by
    simpa only [model_adv330B0Span2p61_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_12.orders model_adv330B0Span2p61_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_12.orders model_adv330B0Span2p61_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_12.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_12.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_12.extra.bound := by
    simp only [model_adv330B0Span2p61_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_12.signs i (model_adv330B0Span2p61_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_12 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_12 valid_adv330B0Span2p61_12

private def model_adv330B0Span2p61_13 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3393837878083513071677979566801279235242102807020110693895465370075679432887001326443497750183860258753067161520598541715422278802386791943562909981192924653060657676102260610252731253434533494164383690258477719913297085805461289671371249332809762 (-977227768471322054211/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_13 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p61_13_0

private theorem support_adv330B0Span2p61_13 : ∀ j, ((model_adv330B0Span2p61_13.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_13_0_valid : leaf_adv330B0Span2p61_13_0.Valid model_adv330B0Span2p61_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_13) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_13_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_13 : tree_adv330B0Span2p61_13.Valid model_adv330B0Span2p61_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_13_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_13 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_13.orders model_adv330B0Span2p61_13.signs := by
    simpa only [model_adv330B0Span2p61_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_13.orders model_adv330B0Span2p61_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_13.orders model_adv330B0Span2p61_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_13.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_13.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_13.extra.bound := by
    simp only [model_adv330B0Span2p61_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_13.signs i (model_adv330B0Span2p61_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_13 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_13 valid_adv330B0Span2p61_13

private def model_adv330B0Span2p61_14 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3571492071678669738985286839993206633729192142594928 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_14_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 140209775208544047382034228327390870595145051255558825713681754537068865481896796846002461392543727935720662475375368049036968469246184570926751272184372409120281203456035293930478587269302022388298465065813957730304 (-2569726474870028229/625000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_14 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p61_14_0

private theorem support_adv330B0Span2p61_14 : ∀ j, ((model_adv330B0Span2p61_14.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_14_0_valid : leaf_adv330B0Span2p61_14_0.Valid model_adv330B0Span2p61_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_14) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_14_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_14 : tree_adv330B0Span2p61_14.Valid model_adv330B0Span2p61_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_14_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_14 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_14.orders model_adv330B0Span2p61_14.signs := by
    simpa only [model_adv330B0Span2p61_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_14.orders model_adv330B0Span2p61_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_14.orders model_adv330B0Span2p61_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_14.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_14.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_14.extra.bound := by
    simp only [model_adv330B0Span2p61_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_14.signs i (model_adv330B0Span2p61_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_14 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_14 valid_adv330B0Span2p61_14

private def model_adv330B0Span2p61_15 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 131976127385666204107634542958012668581492858865167175851500614902427115858756 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_15_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 13 26201345097931816571854493487706345567850207938478943231916012672855050338916593270066016908058256384938963288679095547735933994388051124800726464906325614354469127508899410707357409244849763660869632 (-1038507642358643632473/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_15 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p61_15_0

private theorem support_adv330B0Span2p61_15 : ∀ j, ((model_adv330B0Span2p61_15.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_15_0_valid : leaf_adv330B0Span2p61_15_0.Valid model_adv330B0Span2p61_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_15) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_15_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_15 : tree_adv330B0Span2p61_15.Valid model_adv330B0Span2p61_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_15_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_15 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_15.orders model_adv330B0Span2p61_15.signs := by
    simpa only [model_adv330B0Span2p61_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_15.orders model_adv330B0Span2p61_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_15.orders model_adv330B0Span2p61_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_15.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_15.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_15.extra.bound := by
    simp only [model_adv330B0Span2p61_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_15.signs i (model_adv330B0Span2p61_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_15 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_15 valid_adv330B0Span2p61_15

private def model_adv330B0Span2p61_16 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_16_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 726258384296137477199709621501968868932715777928595921462533240123837459172552269328923906744425719312880097390251698264606682257980022115867649039729117652505460389585671634613342143606487649202181627198071763314681901884384088098 (-470896709496927098709/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_16 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p61_16_0

private theorem support_adv330B0Span2p61_16 : ∀ j, ((model_adv330B0Span2p61_16.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_16_0_valid : leaf_adv330B0Span2p61_16_0.Valid model_adv330B0Span2p61_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_16) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_16_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_16 : tree_adv330B0Span2p61_16.Valid model_adv330B0Span2p61_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_16_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_16 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_16.orders model_adv330B0Span2p61_16.signs := by
    simpa only [model_adv330B0Span2p61_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_16.orders model_adv330B0Span2p61_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_16.orders model_adv330B0Span2p61_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_16.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_16.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_16.extra.bound := by
    simp only [model_adv330B0Span2p61_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_16.signs i (model_adv330B0Span2p61_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_16 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_16 valid_adv330B0Span2p61_16

private def model_adv330B0Span2p61_17 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 68757013295427409424212578348233723165145146670080393958429300631144010789400 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_17_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3169424862561548899869122288142316464462622768308997941490451691629140647544909892063861320591512542526153003954712310017643004934734678956530135787047182625525701609239038276313577147993397737088103277537761079488381298602572712136000454624407586 (-240714404850185130003/62500000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_17 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p61_17_0

private theorem support_adv330B0Span2p61_17 : ∀ j, ((model_adv330B0Span2p61_17.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_17_0_valid : leaf_adv330B0Span2p61_17_0.Valid model_adv330B0Span2p61_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_17) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_17_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_17 : tree_adv330B0Span2p61_17.Valid model_adv330B0Span2p61_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_17_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_17 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_17.orders model_adv330B0Span2p61_17.signs := by
    simpa only [model_adv330B0Span2p61_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_17.orders model_adv330B0Span2p61_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_17.orders model_adv330B0Span2p61_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_17.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_17.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_17.extra.bound := by
    simp only [model_adv330B0Span2p61_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_17.signs i (model_adv330B0Span2p61_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_17 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_17 valid_adv330B0Span2p61_17

private def model_adv330B0Span2p61_18 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2204182577470411365666081809585499128086207331859052 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_18_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3066347882389503250205100855031088838546130328202278550037037113704294626259540607622102720160794902481445311632395963470515896670350918352496043999939129683203301903312320635025402022324285066544798009157387424698648554582145346310220767248724002 (-81215130938232517641/20000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_18 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p61_18_0

private theorem support_adv330B0Span2p61_18 : ∀ j, ((model_adv330B0Span2p61_18.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_18_0_valid : leaf_adv330B0Span2p61_18_0.Valid model_adv330B0Span2p61_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_18) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_18_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_18 : tree_adv330B0Span2p61_18.Valid model_adv330B0Span2p61_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_18_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_18 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_18.orders model_adv330B0Span2p61_18.signs := by
    simpa only [model_adv330B0Span2p61_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_18.orders model_adv330B0Span2p61_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_18.orders model_adv330B0Span2p61_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_18.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_18.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_18.extra.bound := by
    simp only [model_adv330B0Span2p61_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_18.signs i (model_adv330B0Span2p61_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_18 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_18 valid_adv330B0Span2p61_18

private def model_adv330B0Span2p61_19 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 272397527145192927323288825193651620404016874890977197709239921833131710872356 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_19_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2592888278557594728353309252305335986345755704050820880282971322426669052553148968005221785036044314929625805945756671913391488707238559079043424375683982191576578573121702790561241437908605479598268926379614671983107012239771505536832047391039488 (-1036418116416358145973/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_19 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p61_19_0

private theorem support_adv330B0Span2p61_19 : ∀ j, ((model_adv330B0Span2p61_19.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_19_0_valid : leaf_adv330B0Span2p61_19_0.Valid model_adv330B0Span2p61_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_19) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_19_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_19 : tree_adv330B0Span2p61_19.Valid model_adv330B0Span2p61_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_19_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_19 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_19.orders model_adv330B0Span2p61_19.signs := by
    simpa only [model_adv330B0Span2p61_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_19.orders model_adv330B0Span2p61_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_19.orders model_adv330B0Span2p61_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_19.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_19.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_19.extra.bound := by
    simp only [model_adv330B0Span2p61_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_19.signs i (model_adv330B0Span2p61_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_19 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_19 valid_adv330B0Span2p61_19

private def model_adv330B0Span2p61_20 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 274647369703226539579955365266592008739604527188168646017255616551587667878440 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_20_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3302497254486619647887487825444341851596030373339966521660183113607920195559554889317703097605968904250759299685726795823186177264142515219496773229191233824361338502087895608341132673832168317372305504240454382572836388919508580646366574076244002 (-237731753478874521147/62500000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_20 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p61_20_0

private theorem support_adv330B0Span2p61_20 : ∀ j, ((model_adv330B0Span2p61_20.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_20_0_valid : leaf_adv330B0Span2p61_20_0.Valid model_adv330B0Span2p61_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_20) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_20_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_20 : tree_adv330B0Span2p61_20.Valid model_adv330B0Span2p61_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_20_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_20 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_20.orders model_adv330B0Span2p61_20.signs := by
    simpa only [model_adv330B0Span2p61_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_20.orders model_adv330B0Span2p61_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_20.orders model_adv330B0Span2p61_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_20.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_20.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_20.extra.bound := by
    simp only [model_adv330B0Span2p61_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_20.signs i (model_adv330B0Span2p61_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_20 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_20 valid_adv330B0Span2p61_20

private def model_adv330B0Span2p61_21 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_21_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 798516317581467755770521207907278633833074394903523262437777640928126562312506193289762832156610351358965011091656585858899331483605377372578516649151604130532430537879749607315577051821570714376679129354546700132820561678145343522 (-517747841902151433303/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_21 : ChartTree 1 0 :=
  .leaf leaf_adv330B0Span2p61_21_0

private theorem support_adv330B0Span2p61_21 : ∀ j, ((model_adv330B0Span2p61_21.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_21_0_valid : leaf_adv330B0Span2p61_21_0.Valid model_adv330B0Span2p61_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_21) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_21_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_21 : tree_adv330B0Span2p61_21.Valid model_adv330B0Span2p61_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_21_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_21 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_21.orders model_adv330B0Span2p61_21.signs := by
    simpa only [model_adv330B0Span2p61_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_21.orders model_adv330B0Span2p61_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_21.orders model_adv330B0Span2p61_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_21.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_21.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_21.extra.bound := by
    simp only [model_adv330B0Span2p61_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_21.signs i (model_adv330B0Span2p61_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_21 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_21 valid_adv330B0Span2p61_21

private def model_adv330B0Span2p61_22 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 272957339081583788864046464296927113783390709546524893566421137329515827522948 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_22_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3441198440376433818093445025765187758368624829506887852272817499429875190198925252271607105491410791565649279948822277044441046310466794657953318134669208492347950345483314744708903782891015758542188839703115180233624589425202499040120725555904546 (-2014076347353892234497/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_22 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p61_22_0

private theorem support_adv330B0Span2p61_22 : ∀ j, ((model_adv330B0Span2p61_22.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_22_0_valid : leaf_adv330B0Span2p61_22_0.Valid model_adv330B0Span2p61_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_22) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_22_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_22 : tree_adv330B0Span2p61_22.Valid model_adv330B0Span2p61_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_22_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_22 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_22.orders model_adv330B0Span2p61_22.signs := by
    simpa only [model_adv330B0Span2p61_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_22.orders model_adv330B0Span2p61_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_22.orders model_adv330B0Span2p61_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_22.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_22.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_22.extra.bound := by
    simp only [model_adv330B0Span2p61_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_22.signs i (model_adv330B0Span2p61_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_22 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_22 valid_adv330B0Span2p61_22

private def model_adv330B0Span2p61_23 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2014758793243157410907934371880038663786426318267667409286625222672933185200443300090888036353782025382449940176512674125749295932 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_23_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 2716718776431763312574400281298275026103978271031111873810129515268010081386320098928433037700724233224148578156888981940169930767383806761515158863570016963730142230655357522873930965609806269432684947282717089770906029144595973814724615397052416 (-2072917279492258058163/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_23 : ChartTree 5 0 :=
  .leaf leaf_adv330B0Span2p61_23_0

private theorem support_adv330B0Span2p61_23 : ∀ j, ((model_adv330B0Span2p61_23.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_23_0_valid : leaf_adv330B0Span2p61_23_0.Valid model_adv330B0Span2p61_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_23) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_23_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_23 : tree_adv330B0Span2p61_23.Valid model_adv330B0Span2p61_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_23_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_23 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_23.orders model_adv330B0Span2p61_23.signs := by
    simpa only [model_adv330B0Span2p61_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_23.orders model_adv330B0Span2p61_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_23.orders model_adv330B0Span2p61_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_23.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_23.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_23.extra.bound := by
    simp only [model_adv330B0Span2p61_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_23.signs i (model_adv330B0Span2p61_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_23 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_23 valid_adv330B0Span2p61_23

private def model_adv330B0Span2p61_24 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 12907956620291975943801392528649675187703099641303579510226913484735132674762541293077064026595114646124 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_24_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 772232615825809578768897625485727454800011038895473867165489043924343112791274770966424774135581000544829692470012347570299281444934779864280648554236797156448108601149273792961862188720904576608933784983559540672254180254452875298 (-62588227008646581579/15625000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_24 : ChartTree 4 0 :=
  .leaf leaf_adv330B0Span2p61_24_0

private theorem support_adv330B0Span2p61_24 : ∀ j, ((model_adv330B0Span2p61_24.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_24_0_valid : leaf_adv330B0Span2p61_24_0.Valid model_adv330B0Span2p61_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_24) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_24_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_24 : tree_adv330B0Span2p61_24.Valid model_adv330B0Span2p61_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_24_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_24 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_24.orders model_adv330B0Span2p61_24.signs := by
    simpa only [model_adv330B0Span2p61_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_24.orders model_adv330B0Span2p61_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_24.orders model_adv330B0Span2p61_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_24.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_24.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_24.extra.bound := by
    simp only [model_adv330B0Span2p61_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_24.signs i (model_adv330B0Span2p61_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_24 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_24 valid_adv330B0Span2p61_24

private def model_adv330B0Span2p61_25 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 12526203538556574357662990597735244600316311559015083360412602901571623054202421003266456084986343750252 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_25_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 753507336733935352215002608725245806456383451212971390825563892969813184080255860631079971350591929676876001637262376056330367789097666252941911275688793188527091241055050619835164478518445950178277750683724262237347373950111989794 (-4885645765648708293/1250000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_25 : ChartTree 4 0 :=
  .leaf leaf_adv330B0Span2p61_25_0

private theorem support_adv330B0Span2p61_25 : ∀ j, ((model_adv330B0Span2p61_25.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_25_0_valid : leaf_adv330B0Span2p61_25_0.Valid model_adv330B0Span2p61_25 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_25) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_25_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_25 : tree_adv330B0Span2p61_25.Valid model_adv330B0Span2p61_25 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_25_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_25 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_25.orders model_adv330B0Span2p61_25.signs := by
    simpa only [model_adv330B0Span2p61_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_25.orders model_adv330B0Span2p61_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_25.orders model_adv330B0Span2p61_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_25.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_25.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_25.extra.bound := by
    simp only [model_adv330B0Span2p61_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_25.signs i (model_adv330B0Span2p61_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_25 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_25 valid_adv330B0Span2p61_25

private def model_adv330B0Span2p61_26 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_26_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 797092434742324941197053229484609509260891494455072263817164823250905821723088013721491796851716437841555583803156686141781263672042419601866021184367121370680902262347902151513651876643850636763976856799150519364698369462738260002 (-103364919245233315353/25000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_26 : ChartTree 1 0 :=
  .leaf leaf_adv330B0Span2p61_26_0

private theorem support_adv330B0Span2p61_26 : ∀ j, ((model_adv330B0Span2p61_26.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_26_0_valid : leaf_adv330B0Span2p61_26_0.Valid model_adv330B0Span2p61_26 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_26) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_26_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_26 : tree_adv330B0Span2p61_26.Valid model_adv330B0Span2p61_26 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_26_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_26 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_26.orders model_adv330B0Span2p61_26.signs := by
    simpa only [model_adv330B0Span2p61_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_26.orders model_adv330B0Span2p61_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_26.orders model_adv330B0Span2p61_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_26.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_26.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_26.extra.bound := by
    simp only [model_adv330B0Span2p61_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_26.signs i (model_adv330B0Span2p61_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_26 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_26 valid_adv330B0Span2p61_26

private def model_adv330B0Span2p61_27 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 984391694391842342158525504367226683248763382486648 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p61_27_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 146680434558183671203308175687458565269624724311535969116444371812381428485232220254513214934676635798512137405122324805614892514965106521291293694748207918156283094105808317037587255779465046914441355469782815428608 (-1029338084583587442867/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p61_27 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p61_27_0

private theorem support_adv330B0Span2p61_27 : ∀ j, ((model_adv330B0Span2p61_27.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p61_27_0_valid : leaf_adv330B0Span2p61_27_0.Valid model_adv330B0Span2p61_27 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p61_27) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p61_27_0 (by decide +kernel)

private theorem valid_adv330B0Span2p61_27 : tree_adv330B0Span2p61_27.Valid model_adv330B0Span2p61_27 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p61_27_0_valid

theorem middlePrimal_replay_adv330B0Span2p61_27 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p61_27.orders model_adv330B0Span2p61_27.signs := by
    simpa only [model_adv330B0Span2p61_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p61_27.orders model_adv330B0Span2p61_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p61_27.orders model_adv330B0Span2p61_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p61_27.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p61_27.extra.eval (chartPoint p X)≤model_adv330B0Span2p61_27.extra.bound := by
    simp only [model_adv330B0Span2p61_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p61_27.signs i (model_adv330B0Span2p61_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p61_27 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p61_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p61_27 valid_adv330B0Span2p61_27
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 28) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 28 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 28 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p61_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_4 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_5 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_6 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_7 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_8 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_9 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_10 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_11 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_12 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_13 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_14 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_15 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_16 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_17 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_18 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_19 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_20 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_21 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_22 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_23 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_24 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_25 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_26 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p61_27 p ha hb X h

#print axioms solution
