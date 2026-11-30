-- Prove2me | solution 1 for Hlawka330.advB0Span2p43
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:13:52.585346+00:00
-- url     : https://prove2.me/submissions/0e1275cf-2944-4c30-9dd2-ec28aef2ddb1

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
private def cap_adv330B0Span2p43_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p43_0_0_valid : cap_adv330B0Span2p43_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p43_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p43_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p43_0_1_valid : cap_adv330B0Span2p43_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p43_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p43_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p43_0_2_valid : cap_adv330B0Span2p43_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p43_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p43_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p43_0_3_valid : cap_adv330B0Span2p43_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p43_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p43_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p43_0_4_valid : cap_adv330B0Span2p43_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p43_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p43_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p43_0_5_valid : cap_adv330B0Span2p43_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p43_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p43_0 : ChartReplay 64 34 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3053384955877768959658544911159787321642302566703780336307994192543116801418641086311677166034209145592701897715685875447717076080026771332668865960984301890000455825296869614298845338147132081791822208824320588103590806607645805797337783108210115109458821507105053601756087575094158798674756032763499199225502781356438440420672688692451218162182887654433706527134648128929188146116713287577536369886256501643484149095527752403886756491228399359035807008283455092564495700050033604448605535923750471842186913354893732614426760099682784714622504608734266599286617470371120894384154576841315961714322168350070419610404031122491091273396547084088761390190618183106716325345166268046725492415246662064417767082064011246395486479090878493385005573761393496604358245569198134350621533337382495283282234287185354260837466658939926335858376206117477902053760618639812125803303576782462732 j.val
  caps := ![cap_adv330B0Span2p43_0_0,cap_adv330B0Span2p43_0_1,cap_adv330B0Span2p43_0_2,cap_adv330B0Span2p43_0_3,cap_adv330B0Span2p43_0_4,cap_adv330B0Span2p43_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p43_0_0 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 207587271602564460120653695776386588209244402128658351069162646363705149628869452051737211233277920757177947581604129607175198168072684522184283186619485341358352096173134864472587971221560612869142324765595868618273016594044573472877990267932801 (-2087792971137065337339/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_0_1 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 102716829970455925433576838156534542524963251241989021125400380144270610196633055598889211746272925531068287111241505930196820457338638578853097426105761772409909860680864244092842096188945809223842666601238619693634859613352932227912989781082241 (-523617212738278136529/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_0_2 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 1241909796622245184622812365819784193108808552010528313524687900861232977664729026213285618032801981411350695036664636331765805349479908267942762833691832636294763033183956428750732993191468378226876107079847134056288193050163833781065527842734593 (-521175501617812146873/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_0_3 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 206407684221229189010041480692641301543395706337761656424130573553764601037414384683618058757747695648552636320046553136291597070276857101946915533912853779196467907001737472623927770087659533155536590280159030952548945721598629763164763687071873 (-1044056518522321813257/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_0_4 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 1106880368508055235832238901911814010527084592680924006428335849734553106260499177870367703899517956275722481875670508672043057176153658024231232840869813645470318885483813663605583278328872874119964165179314993023682741107696467078473142418526723 (-1041631596529406696859/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_0_5 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 787243757047026649214655510479879627352325186833373491446584839036447243354331021156599923111185695579892207645972821048155837257600196743257159874246573426822161535701809426908507339783700112076920240167992501155959605123343908503289021784989825 (-1018951327252345546077/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_0_6 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 539464690558751544993143666535087103651126554420730479907571268531326356799163305308362474234088058313260664540178550331736677456607891165602435273872954118921331518422496147996639717149594555190010971402483378797693233901758128206519269587591297 (-2032873313998925094681/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_0_7 : ReplayLeaf 34 6 := (decodeReplayLeaf 12 6782118043826578613115538446282720013183025227739436903622885406208216164133095906587672692503167177931035612312347827556797684968524453222090376321865524022894805911396524649301160065 (-1045930742946417593157/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p43_0 : ChartTree 34 6 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv330B0Span2p43_0_0)
      (.split 2 true
        (.leaf leaf_adv330B0Span2p43_0_1)
        (.leaf leaf_adv330B0Span2p43_0_2)))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv330B0Span2p43_0_3)
        (.leaf leaf_adv330B0Span2p43_0_4))
      (.split 2 false
        (.leaf leaf_adv330B0Span2p43_0_5)
        (.split 1 false
          (.leaf leaf_adv330B0Span2p43_0_6)
          (.leaf leaf_adv330B0Span2p43_0_7))))

private theorem support_adv330B0Span2p43_0 : ∀ j, ((model_adv330B0Span2p43_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p43_0_0_valid : leaf_adv330B0Span2p43_0_0.Valid model_adv330B0Span2p43_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p43_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_0_1_valid : leaf_adv330B0Span2p43_0_1.Valid model_adv330B0Span2p43_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true).bisect 2 true false) leaf_adv330B0Span2p43_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_0_2_valid : leaf_adv330B0Span2p43_0_2.Valid model_adv330B0Span2p43_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p43_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_0_3_valid : leaf_adv330B0Span2p43_0_3.Valid model_adv330B0Span2p43_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p43_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_0_4_valid : leaf_adv330B0Span2p43_0_4.Valid model_adv330B0Span2p43_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p43_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_0_5_valid : leaf_adv330B0Span2p43_0_5.Valid model_adv330B0Span2p43_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 2 false false) leaf_adv330B0Span2p43_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_0_6_valid : leaf_adv330B0Span2p43_0_6.Valid model_adv330B0Span2p43_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 2 false true).bisect 1 false false) leaf_adv330B0Span2p43_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_0_7_valid : leaf_adv330B0Span2p43_0_7.Valid model_adv330B0Span2p43_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true).bisect 2 false true).bisect 1 false true) leaf_adv330B0Span2p43_0_7 (by decide +kernel)

private theorem valid_adv330B0Span2p43_0 : tree_adv330B0Span2p43_0.Valid model_adv330B0Span2p43_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p43_0_0_valid,⟨leaf_adv330B0Span2p43_0_1_valid,leaf_adv330B0Span2p43_0_2_valid⟩⟩,⟨⟨leaf_adv330B0Span2p43_0_3_valid,leaf_adv330B0Span2p43_0_4_valid⟩,⟨leaf_adv330B0Span2p43_0_5_valid,⟨leaf_adv330B0Span2p43_0_6_valid,leaf_adv330B0Span2p43_0_7_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p43_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p43_0.orders model_adv330B0Span2p43_0.signs := by
    simpa only [model_adv330B0Span2p43_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p43_0.orders model_adv330B0Span2p43_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p43_0.orders model_adv330B0Span2p43_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p43_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p43_0_0_valid
    · exact cap_adv330B0Span2p43_0_1_valid
    · exact cap_adv330B0Span2p43_0_2_valid
    · exact cap_adv330B0Span2p43_0_3_valid
    · exact cap_adv330B0Span2p43_0_4_valid
    · exact cap_adv330B0Span2p43_0_5_valid
  have hExtra : model_adv330B0Span2p43_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p43_0.extra.bound := by
    simp only [model_adv330B0Span2p43_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p43_0.signs i (model_adv330B0Span2p43_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p43_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p43_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p43_0 valid_adv330B0Span2p43_0
private def model_adv330B0Span2p43_1 : ChartReplay 64 14 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 141120004551213916365588648692375910786611510110181206931698615449616195113397059983130894345758267499602942833196910746698470053358590047537365985277034248175372184418331958005939868907792137403203713301685032816513543116573983757469108541247984323160341302095897102186428716922515305980806422202571190126847134001610538585459774117234911875397974834027720079272 j.val
  caps := ![cap_adv330B0Span2p43_0_0,cap_adv330B0Span2p43_0_1,cap_adv330B0Span2p43_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p43_1_0 : ReplayLeaf 14 3 := (decodeReplayLeaf 16 266045519713239356490773207472944567472061257823500724430830694881535374596599560793753677218758614307798245238371892687545842547078633765026731465854771821883876687958271720656674073478465797402557636508447438856767458617278100445924660029948035 (-258431074474950102399/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_1_1 : ReplayLeaf 14 3 := (decodeReplayLeaf 16 1501662976075295658366048606462927834294527003980423905051829947596257984117558947160709508685539170864374342133867636960941588465151765393208424236263247373900529122265492442999052201728221126830875313502992978990105109012139640436697967479402626 (-410456915355292161/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_1_2 : ReplayLeaf 14 3 := (decodeReplayLeaf 16 1482425520014055185245960396288908572351808989193622821834797320767530249524215550661777542158134832325257890756034245916731062991162010095221667554865537396507545550735983314535186116248233418357673396817115698676840164985688229136559644774544130 (-206872144243056628551/50000000000000000000:ℚ) true)

private def tree_adv330B0Span2p43_1 : ChartTree 14 3 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv330B0Span2p43_1_0)
      (.leaf leaf_adv330B0Span2p43_1_1))
    (.leaf leaf_adv330B0Span2p43_1_2)

private theorem support_adv330B0Span2p43_1 : ∀ j, ((model_adv330B0Span2p43_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p43_1_0_valid : leaf_adv330B0Span2p43_1_0.Valid model_adv330B0Span2p43_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p43_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_1_1_valid : leaf_adv330B0Span2p43_1_1.Valid model_adv330B0Span2p43_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p43_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_1_2_valid : leaf_adv330B0Span2p43_1_2.Valid model_adv330B0Span2p43_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv330B0Span2p43_1_2 (by decide +kernel)

private theorem valid_adv330B0Span2p43_1 : tree_adv330B0Span2p43_1.Valid model_adv330B0Span2p43_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p43_1_0_valid,leaf_adv330B0Span2p43_1_1_valid⟩,leaf_adv330B0Span2p43_1_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p43_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p43_1.orders model_adv330B0Span2p43_1.signs := by
    simpa only [model_adv330B0Span2p43_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p43_1.orders model_adv330B0Span2p43_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p43_1.orders model_adv330B0Span2p43_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p43_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p43_0_0_valid
    · exact cap_adv330B0Span2p43_0_1_valid
    · exact cap_adv330B0Span2p43_0_3_valid
  have hExtra : model_adv330B0Span2p43_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p43_1.extra.bound := by
    simp only [model_adv330B0Span2p43_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p43_1.signs i (model_adv330B0Span2p43_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p43_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p43_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p43_1 valid_adv330B0Span2p43_1
private def cap_adv330B0Span2p43_2_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p43_2_2_valid : cap_adv330B0Span2p43_2_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p43_2_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p43_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p43_2_4_valid : cap_adv330B0Span2p43_2_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p43_2_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p43_2 : ChartReplay 64 38 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 161303510683721414419521620086509475730071177895633540694927618038239622491638040829656302522663245508093423889212293774176583305905298608425736049203959930490990393294883767739376479907946855402979669360421166477314262554886628434420589139456009976183103050183765158521153643846704796737046915893290506687804620925395973769924336036763568009772483323288667012076483047353676234876850184865892396607663398448103417479617074688389492177331579468221028131891722844442686740502109162452710553156516263864255097361369613921287186599575283802330586298530604070472286811653934429654627760269835142763620477342313062974064636224433183034038942891176080443495093918431980434423093306326205984730171869150249089437408108168377994960088119438175019238346839863213857490613679865274723841667241050298223680135169289706174195628430031121871295460582639318520043106007515747190082940318028146384350875364108194389746301449724427573242530693428226124125790964018267952954773795096234421373607672361 j.val
  caps := ![cap_adv330B0Span2p43_0_0,cap_adv330B0Span2p43_0_4,cap_adv330B0Span2p43_2_2,cap_adv330B0Span2p43_0_1,cap_adv330B0Span2p43_2_4,cap_adv330B0Span2p43_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p43_2_0 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 309189292191442997722814611350345839700277536754973182330071555444327015193043352766051835711222872372127935851135508981316436189619081921323264955094324256594653267288962034969121119912443393226664104899265875040687297131776859335513508416594049 (-416687748536740113867/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_2_1 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 746028499368082582125098514896732180832657295699262444524560941321508587333533539923381961219272112898731977472174644885340471680269326743320694422612689686299406218523102688563054272701487020196291590522028605533526331008054588259822880143474817 (-254804498004193108293/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_2_2 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 435866042445058655891899272708004469456254770779863172441546220015002173267071906431587715539697839884805100859315318164160448008651722446677988893754537089295480297556618143341777987876140582265397325432649046351456352851796838446053885858971777 (-416516753529651349137/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_2_3 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 1155599590835539686506264538735553127174027371754266506228659160312382156497860363952707728641345614657389511207973873595775255281756847142005178645850537745489374892780639883052532941149143929303999297132279179036180788996978364807427281838932097 (-5094507194250486261/1250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_2_4 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 1693026525046249850340534111781071523873690986449612043305732077396113506821965652989520341360474151337450522538092390101351130312562909945722035195215071370422926248143006480394362106580099072756646689253565263666675046551011376903996322991247874 (-1042173928836960152349/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_2_5 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 1714763574877222075469802556641040598629981198241686490037922055437958941327966192928266932763120160166755136420552442704954788691567573825444576989191865403041960155020260638036933217559694905296534732980137560883532798036848525972257694430138628 (-207450630605481112473/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_2_6 : ReplayLeaf 38 6 := (decodeReplayLeaf 11 956771136245645615599360531563646477924757614492867830599794822767738403912685214818504058530435575458715438525196738658154796401413284348897839696524022216422326436357 (-2096460576212956988313/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p43_2 : ChartTree 38 6 :=
  .split 2 false
    (.split 2 true
      (.leaf leaf_adv330B0Span2p43_2_0)
      (.leaf leaf_adv330B0Span2p43_2_1))
    (.split 1 false
      (.split 1 true
        (.leaf leaf_adv330B0Span2p43_2_2)
        (.leaf leaf_adv330B0Span2p43_2_3))
      (.split 2 true
        (.leaf leaf_adv330B0Span2p43_2_4)
        (.split 1 true
          (.leaf leaf_adv330B0Span2p43_2_5)
          (.leaf leaf_adv330B0Span2p43_2_6))))

private theorem support_adv330B0Span2p43_2 : ∀ j, ((model_adv330B0Span2p43_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p43_2_0_valid : leaf_adv330B0Span2p43_2_0.Valid model_adv330B0Span2p43_2 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false) leaf_adv330B0Span2p43_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_2_1_valid : leaf_adv330B0Span2p43_2_1.Valid model_adv330B0Span2p43_2 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) leaf_adv330B0Span2p43_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_2_2_valid : leaf_adv330B0Span2p43_2_2.Valid model_adv330B0Span2p43_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 1 true false) leaf_adv330B0Span2p43_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_2_3_valid : leaf_adv330B0Span2p43_2_3.Valid model_adv330B0Span2p43_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p43_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_2_4_valid : leaf_adv330B0Span2p43_2_4.Valid model_adv330B0Span2p43_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv330B0Span2p43_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_2_5_valid : leaf_adv330B0Span2p43_2_5.Valid model_adv330B0Span2p43_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B0Span2p43_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_2_6_valid : leaf_adv330B0Span2p43_2_6.Valid model_adv330B0Span2p43_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_adv330B0Span2p43_2_6 (by decide +kernel)

private theorem valid_adv330B0Span2p43_2 : tree_adv330B0Span2p43_2.Valid model_adv330B0Span2p43_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p43_2_0_valid,leaf_adv330B0Span2p43_2_1_valid⟩,⟨⟨leaf_adv330B0Span2p43_2_2_valid,leaf_adv330B0Span2p43_2_3_valid⟩,⟨leaf_adv330B0Span2p43_2_4_valid,⟨leaf_adv330B0Span2p43_2_5_valid,leaf_adv330B0Span2p43_2_6_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p43_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p43_2.orders model_adv330B0Span2p43_2.signs := by
    simpa only [model_adv330B0Span2p43_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p43_2.orders model_adv330B0Span2p43_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p43_2.orders model_adv330B0Span2p43_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p43_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p43_0_0_valid
    · exact cap_adv330B0Span2p43_0_4_valid
    · exact cap_adv330B0Span2p43_2_2_valid
    · exact cap_adv330B0Span2p43_0_1_valid
    · exact cap_adv330B0Span2p43_2_4_valid
    · exact cap_adv330B0Span2p43_0_5_valid
  have hExtra : model_adv330B0Span2p43_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p43_2.extra.bound := by
    simp only [model_adv330B0Span2p43_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p43_2.signs i (model_adv330B0Span2p43_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p43_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p43_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p43_2 valid_adv330B0Span2p43_2

private def model_adv330B0Span2p43_3 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p43_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 13507308770097295926915153955267028910597183920734152688556967875576988445021202265963559175005476992648986956371028399026757720671273094269316446174010498111023016732210114011338797947037040313753600 (-1766194283614234239159/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p43_3 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p43_3_0

private theorem support_adv330B0Span2p43_3 : ∀ j, ((model_adv330B0Span2p43_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p43_3_0_valid : leaf_adv330B0Span2p43_3_0.Valid model_adv330B0Span2p43_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p43_3_0 (by decide +kernel)

private theorem valid_adv330B0Span2p43_3 : tree_adv330B0Span2p43_3.Valid model_adv330B0Span2p43_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p43_3_0_valid

theorem middlePrimal_replay_adv330B0Span2p43_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p43_3.orders model_adv330B0Span2p43_3.signs := by
    simpa only [model_adv330B0Span2p43_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p43_3.orders model_adv330B0Span2p43_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p43_3.orders model_adv330B0Span2p43_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p43_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p43_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p43_3.extra.bound := by
    simp only [model_adv330B0Span2p43_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p43_3.signs i (model_adv330B0Span2p43_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p43_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p43_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p43_3 valid_adv330B0Span2p43_3

private def model_adv330B0Span2p43_4 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p43_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2094407653833452995967862723537447127938674031882881609271303585048473914526736128083395514116211785796462177395054784199158101360181903283911538173780984507050991061946336749879741790935718186943452858275382927794678175797639401272103969836670976 (-466751273080852588101/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p43_4 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p43_4_0

private theorem support_adv330B0Span2p43_4 : ∀ j, ((model_adv330B0Span2p43_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p43_4_0_valid : leaf_adv330B0Span2p43_4_0.Valid model_adv330B0Span2p43_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p43_4_0 (by decide +kernel)

private theorem valid_adv330B0Span2p43_4 : tree_adv330B0Span2p43_4.Valid model_adv330B0Span2p43_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p43_4_0_valid

theorem middlePrimal_replay_adv330B0Span2p43_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p43_4.orders model_adv330B0Span2p43_4.signs := by
    simpa only [model_adv330B0Span2p43_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p43_4.orders model_adv330B0Span2p43_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p43_4.orders model_adv330B0Span2p43_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p43_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p43_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p43_4.extra.bound := by
    simp only [model_adv330B0Span2p43_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p43_4.signs i (model_adv330B0Span2p43_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p43_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p43_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p43_4 valid_adv330B0Span2p43_4
private def model_adv330B0Span2p43_5 : ChartReplay 64 56 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1503985783090726334292280293956618207931756469401527992995190125387905545348152288940542501079765948295709181932413274854720034554882715786811286914910095679033650584342179425696656338961333953259290226503070567067892297427290497278595633743737234404032486851838779632120578808437583677982631751124205982046908787483125167412829417670463118315773108967834292269133851692925412541678695036447501888231035906368277541387320371859560619856884954634920519674223641946041376341102309167374437536803516311709997645707155340175414752830494822064296084011335497595946293794405702093044781626479750399437759403286805890551813420643147705501093829207989031114844338792007714871443531086373375406215351803731365572452131534728843329251745433317109286583871598487579808549366345802291760115804790925465349707242134938884304136306957111766777407141035905606241826267195867232038404741165696130409014730489940487238730751083130071562557307616511917467608137285866886479327852336371256255150571152727740104782317328422140126310997660096741942501562089027066601374834376571787886463190185415796328256853303655076657239256154012474004625782864246862451379816506811915458742341443805286448818446991024689058575341597180972267811702580480964145622282459378979758021968541015297501290049903387722402998435495071239534514789259368278546096284149337257377143508254198752182415652651887200965212437333382650265823665787116674214389905902261957827894568890336231209851054616 j.val
  caps := ![cap_adv330B0Span2p43_0_0,cap_adv330B0Span2p43_0_1,cap_adv330B0Span2p43_0_2,cap_adv330B0Span2p43_0_3,cap_adv330B0Span2p43_2_4]
  extra := asRow 0 0

private def leaf_adv330B0Span2p43_5_0 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 395507728808465158318755416172635093104201178967565643746747750138907397966845705207649893945083254919256275383982351113542310129782780223347967253484317546838744685429058972994793030894778709726164551419869295590699157839256313067462933868425472 (-412650747089197751391/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_5_1 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 1016572453646455107080386199383256950595496472066857496920972390956467438785775269068512661961248438241794626576592890259768900601996738277243901294301284623108587518561532542586845958907995520020663068440363763200535479497837400668542119234035842 (-417084520300786548207/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_5_2 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 1594785756764032396723232749060543964949895368868636267212315888317959398409915766940895961379720531920171760644336581089234706535439438286983505777134361047242236821704308390775796334890801588033704634407985929802638067700209908799186465422729346 (-1041948873946207174803/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_5_3 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 558048368642393562331996554058271621841433055600680542702752430964053378194684328505954194766380503920102038022669376258801119830947458831629089981576086206438131389813814764396229687576853069644423985339751651065315841759770373245897535436566658 (-8385977970510736041/2000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_5_4 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 1708496136202011852481156271239408877496708793765016211625196409760190145423367804336591286981044086278095675241324736182097177841439873246322663161243002061154074088054507076526997119648168665673727305044100534820162260919258667878872580824141954 (-2072204406835994913/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_5_5 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 3461268252176804181959495718808443336931369142323029300633788319390344250186481760716505941660765957455989246049395970213659214751148349507165920211805622623338200542198208489837477016023517262710537407804510505457713041372498195378240208080134274 (-398657520248075319/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_5_6 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 2668561751071152292937502278752164351921037304744526844378921931799413916725082071986237336377044039140188218467412336735252181308329235255520912395735801624971607979160394737275566208587848770986191966092085552958930498531403225811201287988084995 (-10268115699808239/2500000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_5_7 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 1314884546575682309555015490995054754288832008262558936888167391177824351205627936675307669613578753499652661504176370312654579745446363430297794156029767970756167379127104703417295536950249665566220422411046376898994236302827323480774118975078532 (-1044923144148796947/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_5_8 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 3025581335197415260307310997351279703221465122826554169384770219341216277661025473232412165116561761587253033913886857357643485375820506690374992435868468641505512610546105856036283753159919670459106238267245608876700006194456800316953340097777794 (-2031890577201930690771/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_5_9 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 2935769744613231114910602753243109366431301693438647077546525312603110528750913756890206039921731444683444074830071736647703455754423000011749179028272427522325308434567241279840833377650767312515419056291278814958227627630610319799486500834820226 (-1016593496282967851649/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_5_10 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 2967341829216455973672699735492214375218370567918905954785227328905121425417494339790696002094868442891831892928259319545172850182090258931275233294454629440195268194821459557877258550026576389040186486984419447573776843660646910490904466792579202 (-1025048735538342069/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p43_5_11 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 3349675305931372988598488931438020601235260205799467481413490063665487496737445741085630186609052454042062082711567288791819404673139391196132601412494634099541263146978629365152190168357741868533930407160081106096208795569527808902505670260879490 (-241127878792558351161/62500000000000000000:ℚ) true)

private def tree_adv330B0Span2p43_5 : ChartTree 56 5 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv330B0Span2p43_5_0)
            (.leaf leaf_adv330B0Span2p43_5_1))
          (.split 2 false
            (.leaf leaf_adv330B0Span2p43_5_2)
            (.leaf leaf_adv330B0Span2p43_5_3)))
        (.split 1 false
          (.leaf leaf_adv330B0Span2p43_5_4)
          (.split 2 false
            (.leaf leaf_adv330B0Span2p43_5_5)
            (.leaf leaf_adv330B0Span2p43_5_6))))
      (.split 1 false
        (.leaf leaf_adv330B0Span2p43_5_7)
        (.leaf leaf_adv330B0Span2p43_5_8)))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv330B0Span2p43_5_9)
        (.leaf leaf_adv330B0Span2p43_5_10))
      (.leaf leaf_adv330B0Span2p43_5_11))

private theorem support_adv330B0Span2p43_5 : ∀ j, ((model_adv330B0Span2p43_5.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p43_5_0_valid : leaf_adv330B0Span2p43_5_0.Valid model_adv330B0Span2p43_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p43_5_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_5_1_valid : leaf_adv330B0Span2p43_5_1.Valid model_adv330B0Span2p43_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p43_5_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_5_2_valid : leaf_adv330B0Span2p43_5_2.Valid model_adv330B0Span2p43_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv330B0Span2p43_5_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_5_3_valid : leaf_adv330B0Span2p43_5_3.Valid model_adv330B0Span2p43_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv330B0Span2p43_5_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_5_4_valid : leaf_adv330B0Span2p43_5_4.Valid model_adv330B0Span2p43_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_adv330B0Span2p43_5_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_5_5_valid : leaf_adv330B0Span2p43_5_5.Valid model_adv330B0Span2p43_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_adv330B0Span2p43_5_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_5_6_valid : leaf_adv330B0Span2p43_5_6.Valid model_adv330B0Span2p43_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_adv330B0Span2p43_5_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_5_7_valid : leaf_adv330B0Span2p43_5_7.Valid model_adv330B0Span2p43_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false) leaf_adv330B0Span2p43_5_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_5_8_valid : leaf_adv330B0Span2p43_5_8.Valid model_adv330B0Span2p43_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true) leaf_adv330B0Span2p43_5_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_5_9_valid : leaf_adv330B0Span2p43_5_9.Valid model_adv330B0Span2p43_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p43_5_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_5_10_valid : leaf_adv330B0Span2p43_5_10.Valid model_adv330B0Span2p43_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p43_5_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p43_5_11_valid : leaf_adv330B0Span2p43_5_11.Valid model_adv330B0Span2p43_5 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p43_5) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p43_5_11 (by decide +kernel)

private theorem valid_adv330B0Span2p43_5 : tree_adv330B0Span2p43_5.Valid model_adv330B0Span2p43_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B0Span2p43_5_0_valid,leaf_adv330B0Span2p43_5_1_valid⟩,⟨leaf_adv330B0Span2p43_5_2_valid,leaf_adv330B0Span2p43_5_3_valid⟩⟩,⟨leaf_adv330B0Span2p43_5_4_valid,⟨leaf_adv330B0Span2p43_5_5_valid,leaf_adv330B0Span2p43_5_6_valid⟩⟩⟩,⟨leaf_adv330B0Span2p43_5_7_valid,leaf_adv330B0Span2p43_5_8_valid⟩⟩,⟨⟨leaf_adv330B0Span2p43_5_9_valid,leaf_adv330B0Span2p43_5_10_valid⟩,leaf_adv330B0Span2p43_5_11_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p43_5 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p43_5.orders model_adv330B0Span2p43_5.signs := by
    simpa only [model_adv330B0Span2p43_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p43_5.orders model_adv330B0Span2p43_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p43_5.orders model_adv330B0Span2p43_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p43_5.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p43_0_0_valid
    · exact cap_adv330B0Span2p43_0_1_valid
    · exact cap_adv330B0Span2p43_0_2_valid
    · exact cap_adv330B0Span2p43_0_3_valid
    · exact cap_adv330B0Span2p43_2_4_valid
  have hExtra : model_adv330B0Span2p43_5.extra.eval (chartPoint p X)≤model_adv330B0Span2p43_5.extra.bound := by
    simp only [model_adv330B0Span2p43_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p43_5.signs i (model_adv330B0Span2p43_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p43_5 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p43_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p43_5 valid_adv330B0Span2p43_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p43_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p43_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p43_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p43_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p43_4 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p43_5 p ha hb X h

#print axioms solution
