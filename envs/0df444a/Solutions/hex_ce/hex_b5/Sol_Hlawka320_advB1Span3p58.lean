-- Prove2me | solution 1 for Hlawka320.advB1Span3p58
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:07:24.890176+00:00
-- url     : https://prove2.me/submissions/dcd5dcf2-dc33-4d54-b13e-9a6de5e4d265

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span3N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112282486246, 10112282486249), (10224944051702, 10224944051705), (10337983045403, 10337983045406),
  (10451397836146, 10451397836149), (10565186812104, 10565186812107), (10679348380448, 10679348380451), (10793880966988, 10793880966991),
  (10908783015813, 10908783015816), (11024052988949, 11024052988952), (11139689366022, 11139689366025), (11255690643930, 11255690643933),
  (11372055336523, 11372055336526), (11488781974294, 11488781974297), (11605869104072, 11605869104075), (11723315288732, 11723315288735),
  (11841119106900, 11841119106903), (11959279152679, 11959279152682), (12077794035368, 12077794035371), (12196662379201, 12196662379204),
  (12315882823080, 12315882823083), (12435454020324, 12435454020327), (12555374638421, 12555374638424), (12675643358783, 12675643358786),
  (12796258876510, 12796258876513), (12917219900159, 12917219900162), (13038525151517, 13038525151520), (13160173365382, 13160173365385),
  (13282163289347, 13282163289350), (13404493683587, 13404493683590), (13527163320656, 13527163320659), (13650170985285, 13650170985288),
  (13773515474183, 13773515474186), (13897195595850, 13897195595853), (14021210170382, 14021210170385), (14145558029292, 14145558029295),
  (14270238015330, 14270238015333), (14395248982302, 14395248982305), (14520589794906, 14520589794909), (14646259328557, 14646259328560),
  (14772256469223, 14772256469226), (14898580113266, 14898580113269), (15025229167283, 15025229167286), (15152202547951, 15152202547954),
  (15279499181876, 15279499181879), (15407118005444, 15407118005447), (15535057964677, 15535057964680), (15663318015089, 15663318015092),
  (15791897121550, 15791897121553), (15920794258144, 15920794258147), (16050008408042, 16050008408045), (16179538563364, 16179538563367),
  (16309383725056, 16309383725059), (16439542902763, 16439542902766), (16570015114702, 16570015114705), (16700799387546, 16700799387549),
  (16831894756301, 16831894756304), (16963300264194, 16963300264197), (17095014962554, 17095014962557), (17227037910705, 17227037910708),
  (17359368175852, 17359368175855), (17492004832977, 17492004832980), (17624946964729, 17624946964732), (17758193661326, 17758193661329),
  (17891744020448, 17891744020451), (18025597147140, 18025597147143), (18159752153712, 18159752153715), (18294208159647, 18294208159650),
  (18428964291502, 18428964291505), (18564019682816, 18564019682819), (18699373474021, 18699373474024), (18835024812353, 18835024812356),
  (18970972851759, 18970972851762), (19107216752819, 19107216752822), (19243755682654, 19243755682657), (19380588814845, 19380588814848),
  (19517715329356, 19517715329359), (19655134412445, 19655134412448), (19792845256592, 19792845256595), (19930847060420, 19930847060423),
  (20069139028616, 20069139028619), (20207720371859, 20207720371862), (20346590306747, 20346590306750), (20485748055720, 20485748055723),
  (20625192846995, 20625192846998), (20764923914491, 20764923914494), (20904940497764, 20904940497767), (21045241841936, 21045241841939),
  (21185827197632, 21185827197635), (21326695820911, 21326695820914), (21467846973205, 21467846973208), (21609279921253, 21609279921256),
  (21750993937041, 21750993937044), (21892988297738, 21892988297741), (22035262285640, 22035262285643), (22177815188106, 22177815188109),
  (22320646297504, 22320646297507), (22463754911148, 22463754911151), (22607140331250, 22607140331253), (22750801864855, 22750801864858),
  (22894738823793, 22894738823796), (23038950524622, 23038950524625), (23183436288577, 23183436288580), (23328195441514, 23328195441517),
  (23473227313865, 23473227313868), (23618531240579, 23618531240582), (23764106561082, 23764106561085), (23909952619218, 23909952619221),
  (24056068763208, 24056068763211), (24202454345600, 24202454345603), (24349108723220, 24349108723223), (24496031257131, 24496031257134),
  (24643221312580, 24643221312583), (24790678258960, 24790678258963), (24938401469765, 24938401469768), (25086390322541, 25086390322544),
  (25234644198849, 25234644198852), (25383162484221, 25383162484224), (25531944568117, 25531944568120), (25680989843888, 25680989843891),
  (25830297708728, 25830297708731), (25979867563643, 25979867563646), (26129698813405, 26129698813408), (26279790866518, 26279790866521),
  (26430143135177, 26430143135180), (26580755035230, 26580755035233), (26731625986143, 26731625986146), (26882755410962, 26882755410965),
  (27034142736279, 27034142736282)
]

def supportGridAdverse375BLower320B1Span3N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B1Span3N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span3N128 : supportGridAdverse375BLower320B1Span3N128.Valid (33/23:ℚ) (33/23:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (13/4 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (475452570611/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (51394582311/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2475452570611/2000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2475452570611/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(13/4:ℚ)) ⟨2475452570611, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14021889487007/10000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14021889487007/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(13/4:ℚ)) ⟨14021889487007, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (13/4 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118099/100000:ℚ),(113283/50000:ℚ),(71317/100000:ℚ),(475452570611/2000000000000:ℚ),(51394582311/312500000000:ℚ)⟩
private def cap_adv320B1Span3p58_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p58_0_0_valid : cap_adv320B1Span3p58_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p58_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p58_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p58_0_1_valid : cap_adv320B1Span3p58_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p58_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p58_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p58_0_2_valid : cap_adv320B1Span3p58_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p58_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p58_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p58_0_3_valid : cap_adv320B1Span3p58_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p58_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p58_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p58_0_4_valid : cap_adv320B1Span3p58_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p58_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p58_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p58_0_5_valid : cap_adv320B1Span3p58_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p58_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p58_0 : ChartReplay 128 36 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 45449573987079193259208924945619534544035822617938023816049339160500542588323876800944745884408245701154098107991764778717166114721528661186312971038239320759134418718419775773197648458467534839289131585358057154379174675822949284989461116738917943540481288381472504009684662153974406159632487397568562586523895652021965648430612374368333393358371988053667627870137968005231255374580620523710581100528844007658331563789611191086662435089998319910257362745737757869229764497226778154020488593073191181228602754900269017657512635243054642129161091446911558071043834173788777466030141637051414426033191465439170605435868152667271241889813822443539389030233583424815789751936263813594716916810801321594788469517208761920935328499710722467592012028772379681707268453450659669668737643993066108873765918331599844483383477706953561130225220285239536122350121555737633257088853041986349700041640872503867142614186541691896551524029428848669 j.val
  caps := ![cap_adv320B1Span3p58_0_0,cap_adv320B1Span3p58_0_1,cap_adv320B1Span3p58_0_2,cap_adv320B1Span3p58_0_3,cap_adv320B1Span3p58_0_4,cap_adv320B1Span3p58_0_5]
  extra := asRow 0 0

private def leaf_adv320B1Span3p58_0_0 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 2875228809916467703839761101208174908744640493276236386081617167525029021431696946797430958193604073471992141987255945269916261152293405502287862710515651204775597054907264325753986429112902883399741318560424452843753169230443598324128811269189888 (-2030734778287615173657/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_0_1 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 3424259964619448331048536508544935923978437507624160069462608435111451872128386910096117099136803776017272240830902796506287596972749805276570259436868188163865555367250416928270809695575761325504281007690642656505520573454045405310374219814494337 (-1971975124279880247/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_0_2 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 465166001130280065356460513317305638236145936404688945368992110417634443681403536483208274246257768255821031316540149884576859901971587019866242945938850841821652327448904494368162421784920439526646978295291860388905716591655123511477425688076418 (-2034248039197310625309/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_0_3 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 863182178946565608079922388897523712019580990255306181408534093062219769084006755984350059547455845982872922681629981092562665824490283560304632047116438541472334369161858565602283105535823899903232407273965056334147956997251672226382841639633026 (-2042569315423097417433/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_0_4 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 1174490127817750751974979089037399691117621898571220724263612379493080556685303982939938776725757119826176137661823371802519240993283645216837884456139712223207350516565770419924025699362827314935341056810968563958697479232368596183365155535937666 (-2026882921543319381241/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_0_5 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 790310262278210326010431263855602439963565173412244385087963608049514342564696503264515235593632433507245829556503529716725386791181448898650579414453247521498774421828852938292533367566186530924233133477362824560036919269545205925547212944859266 (-2032852896400623501393/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_0_6 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 2964751566078595936971469016994712851052289469614591303035754977286476701352520601800239781918475715773012748960091633311529129069164987790789370966867908202565557270824193682889786122761992208573725050334817736333541793777919246648548762237067394 (-506141884344392097771/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_0_7 : ReplayLeaf 36 6 := (decodeReplayLeaf 16 2416151331808340163223908436379545990578401169048014595202168857530823015826707795314421949139297664433780412463070618948211375268705600814194911171987557290007716446299006715973996155852738583596606359832836127770100628254940289885305920965714050 (-404166097330499298357/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p58_0 : ChartTree 36 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv320B1Span3p58_0_0)
          (.leaf leaf_adv320B1Span3p58_0_1))
        (.leaf leaf_adv320B1Span3p58_0_2))
      (.split 1 true
        (.leaf leaf_adv320B1Span3p58_0_3)
        (.split 0 false
          (.leaf leaf_adv320B1Span3p58_0_4)
          (.leaf leaf_adv320B1Span3p58_0_5))))
    (.split 1 true
      (.leaf leaf_adv320B1Span3p58_0_6)
      (.leaf leaf_adv320B1Span3p58_0_7))

private theorem support_adv320B1Span3p58_0 : ∀ j, ((model_adv320B1Span3p58_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p58_0_0_valid : leaf_adv320B1Span3p58_0_0.Valid model_adv320B1Span3p58_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv320B1Span3p58_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_0_1_valid : leaf_adv320B1Span3p58_0_1.Valid model_adv320B1Span3p58_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span3p58_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_0_2_valid : leaf_adv320B1Span3p58_0_2.Valid model_adv320B1Span3p58_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p58_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_0_3_valid : leaf_adv320B1Span3p58_0_3.Valid model_adv320B1Span3p58_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p58_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_0_4_valid : leaf_adv320B1Span3p58_0_4.Valid model_adv320B1Span3p58_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv320B1Span3p58_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_0_5_valid : leaf_adv320B1Span3p58_0_5.Valid model_adv320B1Span3p58_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_adv320B1Span3p58_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_0_6_valid : leaf_adv320B1Span3p58_0_6.Valid model_adv320B1Span3p58_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false) leaf_adv320B1Span3p58_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_0_7_valid : leaf_adv320B1Span3p58_0_7.Valid model_adv320B1Span3p58_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_adv320B1Span3p58_0_7 (by decide +kernel)

private theorem valid_adv320B1Span3p58_0 : tree_adv320B1Span3p58_0.Valid model_adv320B1Span3p58_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p58_0_0_valid,leaf_adv320B1Span3p58_0_1_valid⟩,leaf_adv320B1Span3p58_0_2_valid⟩,⟨leaf_adv320B1Span3p58_0_3_valid,⟨leaf_adv320B1Span3p58_0_4_valid,leaf_adv320B1Span3p58_0_5_valid⟩⟩⟩,⟨leaf_adv320B1Span3p58_0_6_valid,leaf_adv320B1Span3p58_0_7_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p58_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p58_0.orders model_adv320B1Span3p58_0.signs := by
    simpa only [model_adv320B1Span3p58_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p58_0.orders model_adv320B1Span3p58_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p58_0.orders model_adv320B1Span3p58_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p58_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p58_0_0_valid
    · exact cap_adv320B1Span3p58_0_1_valid
    · exact cap_adv320B1Span3p58_0_2_valid
    · exact cap_adv320B1Span3p58_0_3_valid
    · exact cap_adv320B1Span3p58_0_4_valid
    · exact cap_adv320B1Span3p58_0_5_valid
  have hExtra : model_adv320B1Span3p58_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p58_0.extra.bound := by
    simp only [model_adv320B1Span3p58_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p58_0.signs i (model_adv320B1Span3p58_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p58_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p58_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p58_0 valid_adv320B1Span3p58_0
private def cap_adv320B1Span3p58_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p58_1_3_valid : cap_adv320B1Span3p58_1_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p58_1_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p58_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p58_1_6_valid : cap_adv320B1Span3p58_1_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p58_1_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p58_1_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p58_1_7_valid : cap_adv320B1Span3p58_1_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p58_1_7) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p58_1 : ChartReplay 128 41 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1491382564391964737847238458265121948898748843551317938916442500986450956005986315608041818950593573771319899619871134293086801033981458306996647963577484330637352564453445883349596436477553701269425610419699675842634522172168796013680997838894007557675549358168305573619400983485288509944851879579655741052245865052858141973913954465907820962326057842884554963001967410089746497660513304319572775149165708208140205158042306915270235583965383797283251191932181901950337827531217508083522763745699055715851881526078977150767657966777930569670928602980032226148648790525968369065319337457954736136737597865819884536442969697004220657200885169300401041997948287386876205134029989353397469434282401391323228996473156647306116763820949449679892652777667444646953095929233791077945025741574798534477325690736023009217599094634011016021199651463538002963078130397386979429816719806842188045568807149476293362705518574851683326430633452040307661643729366638316296320433168388725105423354395087464103921038553865380680434011195837366880578303590900512970745758608417 j.val
  caps := ![cap_adv320B1Span3p58_0_0,cap_adv320B1Span3p58_0_1,cap_adv320B1Span3p58_0_3,cap_adv320B1Span3p58_1_3,cap_adv320B1Span3p58_0_4,cap_adv320B1Span3p58_0_5,cap_adv320B1Span3p58_1_6,cap_adv320B1Span3p58_1_7]
  extra := asRow 0 0

private def leaf_adv320B1Span3p58_1_0 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 1575603468103451712834695130346853144929978260268744804575142102363250828393098179069570831446660234459755248624214592429007884273639809424721594752311766466307490062449235209985192785151208165932542049996066003664808640804026689832188187779739904 (-1015443108610795991229/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_1_1 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 3437169214514572333971389267066679503149237137609992837749759238492992254188744196687419331054842743857450016557428882926951598597925225943783972250531901920961876305933498064969134948649172205941152745610956731027098880164121829774146038504038530 (-1979409371731692003/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_1_2 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 519637531971103066860795133349887185562491710288373017030051110165367894196561129787182342608381977672223382590679623077089579625156512996832459628523304061653509179771200529100450077587227118361797643220229254013947995361116120143405915112476802 (-1996334938177389699777/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_1_3 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 1582506738420541382793492182264509547998279841536487900590181501973667707382114111683972237496782419854101500436363124471396551749285035451220756208989640214226757222421798697597708765894181910843280722315134854677968005527367408064813014117945474 (-1993332882984528057417/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_1_4 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 552368210128972361740918544295161484013181679304038467700832982642063582688646030670693452317989472606693142085593420623297243429708860050879836599211524500323243665346367203731159329712200585153392008497416501046053854563942327385511936565379202 (-1965082277812473317487/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_1_5 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 2412665262606512574514635168320453035781830125257560648961425462831260514461475089609610196944790184079740783920677536040939558672136298498424234950156823613343214033871540999878879960035247848736213661070668290283979709686117842724097949475934338 (-24972681889109437473/6250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_1_6 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 1736003519022837233595770577169145028492100121989032993879714825315131549136602440358981131865568558862650128426855889516014977623299818073970573971623626975436775679358407771798418380856833191705474151093187812527560345956705957869079038117761154 (-394455679432600096221/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_1_7 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 564838282714124697919209995688689242828089572401092091881678147652390501196073401715969357799443347635015619257033568126654764172112520666667539844679722719538717887607439659064341993636289786989191291382331734692028504063999914885961241131503746 (-987487590604299459/244140625000000000:ℚ) true)
private def leaf_adv320B1Span3p58_1_8 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 2962965866604084495362109245180072911532270705903583754331711023759676995274932281756820948804576753292371434286242752826318388452674642250703660400637878425269389675322715138268499811047212981795396638265303932695455280251154540292634182985375874 (-404920228521505055661/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p58_1_9 : ReplayLeaf 41 8 := (decodeReplayLeaf 16 2459616914123724380740169964516651463449755696525829410921787721917378568366507943343627983404953043379048841207324407929996539783648506116748869818659117344807165496482272346305184580207520409575505021976815403877056856850466441109675821641113730 (-2020406449731609999447/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p58_1 : ChartTree 41 8 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p58_1_0)
          (.leaf leaf_adv320B1Span3p58_1_1))
        (.split 0 false
          (.leaf leaf_adv320B1Span3p58_1_2)
          (.leaf leaf_adv320B1Span3p58_1_3)))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B1Span3p58_1_4)
          (.leaf leaf_adv320B1Span3p58_1_5))
        (.split 1 false
          (.leaf leaf_adv320B1Span3p58_1_6)
          (.leaf leaf_adv320B1Span3p58_1_7))))
    (.split 1 false
      (.leaf leaf_adv320B1Span3p58_1_8)
      (.leaf leaf_adv320B1Span3p58_1_9))

private theorem support_adv320B1Span3p58_1 : ∀ j, ((model_adv320B1Span3p58_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p58_1_0_valid : leaf_adv320B1Span3p58_1_0.Valid model_adv320B1Span3p58_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p58_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_1_1_valid : leaf_adv320B1Span3p58_1_1.Valid model_adv320B1Span3p58_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p58_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_1_2_valid : leaf_adv320B1Span3p58_1_2.Valid model_adv320B1Span3p58_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B1Span3p58_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_1_3_valid : leaf_adv320B1Span3p58_1_3.Valid model_adv320B1Span3p58_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B1Span3p58_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_1_4_valid : leaf_adv320B1Span3p58_1_4.Valid model_adv320B1Span3p58_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p58_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_1_5_valid : leaf_adv320B1Span3p58_1_5.Valid model_adv320B1Span3p58_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p58_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_1_6_valid : leaf_adv320B1Span3p58_1_6.Valid model_adv320B1Span3p58_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span3p58_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_1_7_valid : leaf_adv320B1Span3p58_1_7.Valid model_adv320B1Span3p58_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span3p58_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_1_8_valid : leaf_adv320B1Span3p58_1_8.Valid model_adv320B1Span3p58_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) leaf_adv320B1Span3p58_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p58_1_9_valid : leaf_adv320B1Span3p58_1_9.Valid model_adv320B1Span3p58_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p58_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) leaf_adv320B1Span3p58_1_9 (by decide +kernel)

private theorem valid_adv320B1Span3p58_1 : tree_adv320B1Span3p58_1.Valid model_adv320B1Span3p58_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p58_1_0_valid,leaf_adv320B1Span3p58_1_1_valid⟩,⟨leaf_adv320B1Span3p58_1_2_valid,leaf_adv320B1Span3p58_1_3_valid⟩⟩,⟨⟨leaf_adv320B1Span3p58_1_4_valid,leaf_adv320B1Span3p58_1_5_valid⟩,⟨leaf_adv320B1Span3p58_1_6_valid,leaf_adv320B1Span3p58_1_7_valid⟩⟩⟩,⟨leaf_adv320B1Span3p58_1_8_valid,leaf_adv320B1Span3p58_1_9_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p58_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p58_1.orders model_adv320B1Span3p58_1.signs := by
    simpa only [model_adv320B1Span3p58_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p58_1.orders model_adv320B1Span3p58_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p58_1.orders model_adv320B1Span3p58_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p58_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p58_0_0_valid
    · exact cap_adv320B1Span3p58_0_1_valid
    · exact cap_adv320B1Span3p58_0_3_valid
    · exact cap_adv320B1Span3p58_1_3_valid
    · exact cap_adv320B1Span3p58_0_4_valid
    · exact cap_adv320B1Span3p58_0_5_valid
    · exact cap_adv320B1Span3p58_1_6_valid
    · exact cap_adv320B1Span3p58_1_7_valid
  have hExtra : model_adv320B1Span3p58_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p58_1.extra.bound := by
    simp only [model_adv320B1Span3p58_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p58_1.signs i (model_adv320B1Span3p58_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p58_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p58_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p58_1 valid_adv320B1Span3p58_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p58_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p58_1 p ha hb X h

#print axioms solution
