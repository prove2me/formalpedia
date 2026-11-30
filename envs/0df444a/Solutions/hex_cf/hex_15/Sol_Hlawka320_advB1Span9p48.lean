-- Prove2me | solution 1 for Hlawka320.advB1Span9p48
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:14:47.846481+00:00
-- url     : https://prove2.me/submissions/30754941-e9d3-4ed3-a14b-cc3db431d462

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span9N128 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLower320B1Span9N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B1Span9N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span9N128 : supportGridAdverse375BLower320B1Span9N128.Valid (33/23:ℚ) (33/23:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (131/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2357128302609/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1628625513187/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12357128302609/10000000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12357128302609/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(131/40:ℚ)) ⟨12357128302609, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3496438453949/2500000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3496438453949/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(131/40:ℚ)) ⟨3496438453949, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (131/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(202642597/170300000:ℚ),(191270949/85150000:ℚ),(71317/100000:ℚ),(2357128302609/10000000000000:ℚ),(1628625513187/10000000000000:ℚ)⟩
private def cap_adv320B1Span9p48_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_0_valid : cap_adv320B1Span9p48_0_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4880097527037/5000000000000:ℚ),(10890869/100000000:ℚ),(1289179/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_1_valid : cap_adv320B1Span9p48_0_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_1) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(3026057/50000000:ℚ),(10890869/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_2_valid : cap_adv320B1Span9p48_0_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_2) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_3_valid : cap_adv320B1Span9p48_0_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_3) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(609477/10000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_4_valid : cap_adv320B1Span9p48_0_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4880097527037/5000000000000:ℚ),(1289179/100000000:ℚ),(10890869/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_5_valid : cap_adv320B1Span9p48_0_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_5) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_6_valid : cap_adv320B1Span9p48_0_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_6) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9760195062063/10000000000000:ℚ),(10890869/100000000:ℚ),(3026057/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_7_valid : cap_adv320B1Span9p48_0_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_7) (p:=(131/40:ℚ)) (caps:=![⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(10261949/25000000:ℚ),(571023/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_8_valid : cap_adv320B1Span9p48_0_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_8) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(22438879/100000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_9_valid : cap_adv320B1Span9p48_0_9.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_9) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(412617436101/500000000000:ℚ),(571023/10000000:ℚ),(10261949/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_10_valid : cap_adv320B1Span9p48_0_10.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_10) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(609477/10000000:ℚ),(23571283/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_11_valid : cap_adv320B1Span9p48_0_11.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_11) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(23571283/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_12_valid : cap_adv320B1Span9p48_0_12.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_12) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span9p48_0_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8252348702609/10000000000000:ℚ),(10261949/25000000:ℚ),(22438879/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_0_13_valid : cap_adv320B1Span9p48_0_13.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_0_13) (p:=(131/40:ℚ)) (caps:=![⟨(1033062897693/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1033062897693/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span9p48_0 : ChartReplay 128 77 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span9N128 (by decide) (33/23:ℚ) 3006630925913226309181806122853638743144220826832281471943349561963074554794391933650788033745655211481974672921465733276781159412896884354145188284074867771632522596475531371593178697122807218507726791109145050058417754222353978209356576029464703074788892735977529222985916515644314994572820059302358791538630621757822915811031868547566441955284942410801532211955660971422902916916037222775352574344556036416487279482598076277260060984954586117869512952002021501628948500965222360666011760098796876809736228746698414445844035965856388560624821901070246252427705533352721731610973719895139230177373028279867872790536586430481148511052158143650538747285070563275578884473569035733954528460838607756904643124940473903379269420148614517520071049389056676290972905196302870769826598632943924632688518560842248531619565526974280448277627564858459446967643390771887387502740752338914916424683623946600739929102975256622290596801773908283802066992208280969735554917543147243314778734342895284128821346926506863055093910529023572848731268644638249952416392413528296706909117024698443931261373987033258214802833151506889049264654996260016688673191539925213008771654291659431047919613631608187583078212005562017407966708140195212945659875566381411350710877117703263479734266363224395827158889656681096157436116365995667021040304704238973904281086030701888771013363815107420327755287065721308057576342834144829684625934070773067725184088760357558908765342057415389565507034122445642078607566528192693311062528934593089153616353221210966132603153610923205472526675810414453120031399171296182006676223505278064543401404160597235153856797412809137840161936506338515818086116104458201405556029450452221003203451236662744887755623330143534607001981345926312238666540286181188462897571047745580775120785014485397385172436274345887570031378133628417545564523395354130889769828396159406115156431108149121395868755238276092878720728238259040467369622346478812912438559144242550143914531639459184849211575606730160 j.val
  caps := ![cap_adv320B1Span9p48_0_0,cap_adv320B1Span9p48_0_1,cap_adv320B1Span9p48_0_2,cap_adv320B1Span9p48_0_3,cap_adv320B1Span9p48_0_4,cap_adv320B1Span9p48_0_5,cap_adv320B1Span9p48_0_6,cap_adv320B1Span9p48_0_7,cap_adv320B1Span9p48_0_8,cap_adv320B1Span9p48_0_9,cap_adv320B1Span9p48_0_10,cap_adv320B1Span9p48_0_11,cap_adv320B1Span9p48_0_12,cap_adv320B1Span9p48_0_13]
  extra := asRow 0 0

private def leaf_adv320B1Span9p48_0_0 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3593942907459726308807010751525387498083410200948655670316638688242134454789057823515425850642953012804997997943479056293406912792225286758596781390317715563514041507697013271374104215580938111836291555107482684387221891711099579089242036324606082 (-3524686809080453689929561/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_1 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3554411141096565015664301914555346572902108987588959728822399637042463838227011952697956754732861279770568024608548727914241133465566211219417069794822184368461916099958185937989526495047355545252285292876214183341052036923389843403951926591668352 (-139436671209567219299481/34060000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_2 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3483715940436574843004560010004007574963054840761909173458310540935669006826734786427196204328834577511023296826665405447089436007586181432726636196260321143927163241904087605252554354790919966864232503496501564339009205261211158268141165618233474 (-3416583956745002741264781/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_3 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3578731004643023678526273343107194110845910503082771578195436549974336291605207827171519665418481894304374238029910248570239867980001658515683630871431855343182050567524608723270170630583813772157726864961591342013919296125118403537101832142409858 (-140390723057691310223481/34060000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_4 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3554139940447052512221829068699279200810884460161788548703679133888191897152288282382241895759580103253541798617141590569035148892363099555044391591640308962950474155725839888439739733181824123943632796789222429805125341805678304248931294674178178 (-871412708036315480470053/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_5 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3499470062223783476793938202604299117356524569780655334612965940509820146300744953438810036179089631518219112109796919036710494525068679742755500681088871485600551922101789997392356321565090129300441412960078726584265573708971566605522245668466818 (-1716017225405618161418187/425750000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_6 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3578193213650852626373118360286927235330300333790857590028561661324087512853306290674328731536003976363136201675767850463944514907285033083737447263580319200817785616568078385069119932660179212716138330653017823177866844840766376093390694859116674 (-701848115707991479410231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_7 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3500909597980274672224204540299211332500489997728089434092612025282792962506262617768277357433096764365894396332980643356237712097024420387223553768326064523763022079981414825123345916373059827193183570794867328193868349324985097147069653870141570 (-3433446280184776286520927/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_8 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3397284616418958377035452582464130338911226050047532537105803459651738315142465768352969227409003610019851405753605250962682868036741280668472761199470190623676611580347073197261991565605670200382309422206739033798345422261010499395170070317006978 (-16659090849889066323/4257500000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_9 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3549968133682825177746456135370898778092974288053843653123254803567112446429737018175692795658239789905152772916201181048230253952936705534723012714994402578157582929456649118940700937109082882320142278081257437802055300348902108115465397152706690 (-3481559470223323637138841/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_10 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3521496675790889101158596113249507577730600841535900100608309297623281193981183340258853114739564135522308865334129319751681901606909218846778743695211091775547045123046016811934636541331409183692551934596746358895959322920630008658168836142203010 (-690727340285229978367737/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_11 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3484543633774987647155468644235842193443739085038281430807442284267536502164818882614646383492549451000296338458592824937787805974656325060516648548958431921173179870353754327048073851450567189921913372939198386121072809247533093683244677041414274 (-3417395706956947241324649/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_12 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3583269057309363001879825368940830987360014582352753002823977276218355224659002601245365157153439035125049647837848201555309348688033890885818150921652412208475292725154546271117536617638701841585539124015199011968729276939477110659806834287431810 (-3514218716667402628792953/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_13 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3548999161788615967341913776122610169013113238635451003624757414955776160425259469090991632999328599287596764593972077927368338353772831657100095581855606831909276981698212203566270894598736177217428702158721685457613806234475608077030942227308674 (-3480609134144171147220537/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_0_14 : ReplayLeaf 77 14 := (decodeReplayLeaf 16 3427944459344516604030350736298261039863781163298055033164611469745407324777268846005409252431259095984603441959021625960398162158915832443214102514966332491525734892872642243460801308226676278605592463267893503015825511496095873011528053547880578 (-672377426978676639181347/170300000000000000000000:ℚ) true)

private def tree_adv320B1Span9p48_0 : ChartTree 77 14 :=
  .split 2 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.split 1 false
                      (.split 0 true
                        (.split 0 false
                          (.leaf leaf_adv320B1Span9p48_0_0)
                          (.leaf leaf_adv320B1Span9p48_0_1))
                        (.leaf leaf_adv320B1Span9p48_0_2))
                      (.leaf leaf_adv320B1Span9p48_0_3))
                    (.leaf leaf_adv320B1Span9p48_0_4))
                  (.leaf leaf_adv320B1Span9p48_0_5))
                (.leaf leaf_adv320B1Span9p48_0_6))
              (.leaf leaf_adv320B1Span9p48_0_7))
            (.leaf leaf_adv320B1Span9p48_0_8))
          (.leaf leaf_adv320B1Span9p48_0_9))
        (.leaf leaf_adv320B1Span9p48_0_10))
      (.leaf leaf_adv320B1Span9p48_0_11))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv320B1Span9p48_0_12)
        (.leaf leaf_adv320B1Span9p48_0_13))
      (.leaf leaf_adv320B1Span9p48_0_14))

private theorem support_adv320B1Span9p48_0 : ∀ j, ((model_adv320B1Span9p48_0.support j).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span9p48_0_0_valid : leaf_adv320B1Span9p48_0_0.Valid model_adv320B1Span9p48_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span9p48_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_1_valid : leaf_adv320B1Span9p48_0_1.Valid model_adv320B1Span9p48_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span9p48_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_2_valid : leaf_adv320B1Span9p48_0_2.Valid model_adv320B1Span9p48_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span9p48_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_3_valid : leaf_adv320B1Span9p48_0_3.Valid model_adv320B1Span9p48_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span9p48_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_4_valid : leaf_adv320B1Span9p48_0_4.Valid model_adv320B1Span9p48_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span9p48_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_5_valid : leaf_adv320B1Span9p48_0_5.Valid model_adv320B1Span9p48_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span9p48_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_6_valid : leaf_adv320B1Span9p48_0_6.Valid model_adv320B1Span9p48_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span9p48_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_7_valid : leaf_adv320B1Span9p48_0_7.Valid model_adv320B1Span9p48_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span9p48_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_8_valid : leaf_adv320B1Span9p48_0_8.Valid model_adv320B1Span9p48_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span9p48_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_9_valid : leaf_adv320B1Span9p48_0_9.Valid model_adv320B1Span9p48_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span9p48_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_10_valid : leaf_adv320B1Span9p48_0_10.Valid model_adv320B1Span9p48_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span9p48_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_11_valid : leaf_adv320B1Span9p48_0_11.Valid model_adv320B1Span9p48_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span9p48_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_12_valid : leaf_adv320B1Span9p48_0_12.Valid model_adv320B1Span9p48_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span9p48_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_13_valid : leaf_adv320B1Span9p48_0_13.Valid model_adv320B1Span9p48_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span9p48_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_0_14_valid : leaf_adv320B1Span9p48_0_14.Valid model_adv320B1Span9p48_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) leaf_adv320B1Span9p48_0_14 (by decide +kernel)

private theorem valid_adv320B1Span9p48_0 : tree_adv320B1Span9p48_0.Valid model_adv320B1Span9p48_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span9p48_0_0_valid,leaf_adv320B1Span9p48_0_1_valid⟩,leaf_adv320B1Span9p48_0_2_valid⟩,leaf_adv320B1Span9p48_0_3_valid⟩,leaf_adv320B1Span9p48_0_4_valid⟩,leaf_adv320B1Span9p48_0_5_valid⟩,leaf_adv320B1Span9p48_0_6_valid⟩,leaf_adv320B1Span9p48_0_7_valid⟩,leaf_adv320B1Span9p48_0_8_valid⟩,leaf_adv320B1Span9p48_0_9_valid⟩,leaf_adv320B1Span9p48_0_10_valid⟩,leaf_adv320B1Span9p48_0_11_valid⟩,⟨⟨leaf_adv320B1Span9p48_0_12_valid,leaf_adv320B1Span9p48_0_13_valid⟩,leaf_adv320B1Span9p48_0_14_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span9p48_0 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span9p48_0.orders model_adv320B1Span9p48_0.signs := by
    simpa only [model_adv320B1Span9p48_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span9p48_0.orders model_adv320B1Span9p48_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span9p48_0.orders model_adv320B1Span9p48_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span9p48_0.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span9p48_0_0_valid
    · exact cap_adv320B1Span9p48_0_1_valid
    · exact cap_adv320B1Span9p48_0_2_valid
    · exact cap_adv320B1Span9p48_0_3_valid
    · exact cap_adv320B1Span9p48_0_4_valid
    · exact cap_adv320B1Span9p48_0_5_valid
    · exact cap_adv320B1Span9p48_0_6_valid
    · exact cap_adv320B1Span9p48_0_7_valid
    · exact cap_adv320B1Span9p48_0_8_valid
    · exact cap_adv320B1Span9p48_0_9_valid
    · exact cap_adv320B1Span9p48_0_10_valid
    · exact cap_adv320B1Span9p48_0_11_valid
    · exact cap_adv320B1Span9p48_0_12_valid
    · exact cap_adv320B1Span9p48_0_13_valid
  have hExtra : model_adv320B1Span9p48_0.extra.eval (chartPoint p X)≤model_adv320B1Span9p48_0.extra.bound := by
    simp only [model_adv320B1Span9p48_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span9p48_0.signs i (model_adv320B1Span9p48_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span9p48_0 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span9N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span9N128,support_adv320B1Span9p48_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span9p48_0 valid_adv320B1Span9p48_0
private def cap_adv320B1Span9p48_1_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000002609/10000000000000:ℚ),(23571283/100000000:ℚ),(609477/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span9p48_1_7_valid : cap_adv320B1Span9p48_1_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span9p48_1_7) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1033062897693/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span9p48_1 : ChartReplay 128 46 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span9N128 (by decide) (33/23:ℚ) 169383709932014469551372291827412311055061590282923099351825116361800038137368928376711288847593731582516327886535316833505500631762011783171187274940854087756353369463253044769775730142930476767539119829496457617352749525368234425837350950009063670341590379314345026068923604359466815108846062924724939693992988593398548825907734678755854094074473406780528901439504788483007942621734380390678960801033108673262374713132053183363740386313255977536297793792309932326103476791616806580767300128003569356746277660099857749816571148374906128850753324742256591261089788949718701054225345309498841512585859590181572498058317893932926402851969673621065592478548293018591161954066523883582666144221249657085221571819591513453363125232000000238177112782620338583675689975768238572661212024969690740207119525446476476930199255800163982749422073245907942559422601530867440966429004671547359966300835580347451351185762096940528102928404670174487378484283535352885852984307893794783651167658487403115878301770236906201853517288987333875045920820037185179420018670093781062148010185837650131428108223264118140661523519518392838123261535389635071459119590419380345843248937249724462069988386793167280887512 j.val
  caps := ![cap_adv320B1Span9p48_0_0,cap_adv320B1Span9p48_0_4,cap_adv320B1Span9p48_0_1,cap_adv320B1Span9p48_0_2,cap_adv320B1Span9p48_0_3,cap_adv320B1Span9p48_0_8,cap_adv320B1Span9p48_0_9,cap_adv320B1Span9p48_1_7,cap_adv320B1Span9p48_0_12]
  extra := asRow 0 0

private def leaf_adv320B1Span9p48_1_0 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3592716722118155276836008097948696959623567528992376698964407588732963635932745230914759951297479351262199674682258221253581138223490496297524602993404589561472157883710335594467411712099130513818409862127870513935020234633341707826793388741681282 (-3523484269243124551179561/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_1_1 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3557902758294776208963499866777192910219810097634464186669809505658074875173976013994046935973969972507115708969006822440323178488294888478862314044625538013868779304614781739233234723502157922158060843616860006174927716309766201580785516645621890 (-872335299652640350195053/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_1_2 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3554564609616246930274249575134850904629441675204518218947306483776323145165597047190631634770611993313986798246918934079707369288070631494948449765438642298835833207443475209914067320691659907613332338561150991896060365420090635016031241187594368 (-871516843491132703682553/212875000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_1_3 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3465433260691942267779226877034882584864892392530224156051978975208372183435507484233308285983603900560325310408864278009879978508260943552361678744944262509586070481324844549801222302404004238310867303281115135845340437907137105627759235933167746 (-679730709343971640200231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_1_4 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3459828612232586449649623025903954108832912767511059937964739702621164362543312068823960396810876534839986380854429507155535424514961793271404325514930690984991069987529735462686619995335792848674915293166394763501092446274071572404475050867531906 (-678631391319252825390231/170300000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_1_5 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3465444434825502888444295523388218391654874722339376405305784819005517833591964359148033746598055124036761545162959598419768770748948558981189407022178010162517672170672610112471091540666200010200287526931091181278773224978387828887179488957956226 (-212416529775003709097373/53218750000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_1_6 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3491884674867754081676284289130009091355741519083141876241690706241100105600537974417865772976765510716104252725731882467330210949968130131011703343776654378082970144484560246958825923090837387746458114031576108295299541195087635214000839302111362 (-3424595308671552255420927/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_1_7 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3507684170409423922200445223454227023498469698924256459034183275948641830927735254972300919825780232105973521580117241518505794427085679188224319403767306879543488031439583650155049040764880143871298908279597635116588540475680740663882929043067008 (-3440090309471808365497299/851500000000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_1_8 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3524291016636099171272503018436227528821526327126437931122503005492620175430635817121016829870301460288151349342673728177149838551811859216029871873204495093057639733376027921216332309726733222810738545787110035279914601191251669272215829937516672 (-216023571454377408166473/53218750000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_1_9 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3433277907154359104511663449205968121219071283283802202202878298871189980823923477394305630235550071169224745181082313469137071364403075152911434177724649514635761269313500458576027763531729447330408505943822465378700238592501241415085736657465474 (-42088973877370678596471/10643750000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_1_10 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3440719723824629591501820706050226557291420100740674356898678156651220457601483561440238555067303508150820292668349469354952523048486267822383213537892981805696681445025313467590500108775873892404910276277116881249428072747072423668246412255375490 (-42180203813430879358971/10643750000000000000000:ℚ) true)
private def leaf_adv320B1Span9p48_1_11 : ReplayLeaf 46 9 := (decodeReplayLeaf 16 3446277123150464292402361704396249707618203077375695957970909289200817188762064958897497928130592043112123511386614581084973824708705033945791816011953351851084831023067837242466809959468342426687259050303825158923862742039953808063939407955398786 (-1689933285231050130015237/425750000000000000000000:ℚ) true)

private def tree_adv320B1Span9p48_1 : ChartTree 46 9 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 0 true
                (.split 2 true
                  (.split 1 true
                    (.split 0 false
                      (.split 1 false
                        (.leaf leaf_adv320B1Span9p48_1_0)
                        (.leaf leaf_adv320B1Span9p48_1_1))
                      (.leaf leaf_adv320B1Span9p48_1_2))
                    (.leaf leaf_adv320B1Span9p48_1_3))
                  (.leaf leaf_adv320B1Span9p48_1_4))
                (.leaf leaf_adv320B1Span9p48_1_5))
              (.leaf leaf_adv320B1Span9p48_1_6))
            (.leaf leaf_adv320B1Span9p48_1_7))
          (.leaf leaf_adv320B1Span9p48_1_8))
        (.leaf leaf_adv320B1Span9p48_1_9))
      (.leaf leaf_adv320B1Span9p48_1_10))
    (.leaf leaf_adv320B1Span9p48_1_11)

private theorem support_adv320B1Span9p48_1 : ∀ j, ((model_adv320B1Span9p48_1.support j).witness).Valid supportGridAdverse375BLower320B1Span9N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span9p48_1_0_valid : leaf_adv320B1Span9p48_1_0.Valid model_adv320B1Span9p48_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span9p48_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_1_1_valid : leaf_adv320B1Span9p48_1_1.Valid model_adv320B1Span9p48_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span9p48_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_1_2_valid : leaf_adv320B1Span9p48_1_2.Valid model_adv320B1Span9p48_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span9p48_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_1_3_valid : leaf_adv320B1Span9p48_1_3.Valid model_adv320B1Span9p48_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span9p48_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_1_4_valid : leaf_adv320B1Span9p48_1_4.Valid model_adv320B1Span9p48_1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span9p48_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_1_5_valid : leaf_adv320B1Span9p48_1_5.Valid model_adv320B1Span9p48_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B1Span9p48_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_1_6_valid : leaf_adv320B1Span9p48_1_6.Valid model_adv320B1Span9p48_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span9p48_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_1_7_valid : leaf_adv320B1Span9p48_1_7.Valid model_adv320B1Span9p48_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span9p48_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_1_8_valid : leaf_adv320B1Span9p48_1_8.Valid model_adv320B1Span9p48_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span9p48_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_1_9_valid : leaf_adv320B1Span9p48_1_9.Valid model_adv320B1Span9p48_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span9p48_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_1_10_valid : leaf_adv320B1Span9p48_1_10.Valid model_adv320B1Span9p48_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span9p48_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span9p48_1_11_valid : leaf_adv320B1Span9p48_1_11.Valid model_adv320B1Span9p48_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span9p48_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span9p48_1_11 (by decide +kernel)

private theorem valid_adv320B1Span9p48_1 : tree_adv320B1Span9p48_1.Valid model_adv320B1Span9p48_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span9p48_1_0_valid,leaf_adv320B1Span9p48_1_1_valid⟩,leaf_adv320B1Span9p48_1_2_valid⟩,leaf_adv320B1Span9p48_1_3_valid⟩,leaf_adv320B1Span9p48_1_4_valid⟩,leaf_adv320B1Span9p48_1_5_valid⟩,leaf_adv320B1Span9p48_1_6_valid⟩,leaf_adv320B1Span9p48_1_7_valid⟩,leaf_adv320B1Span9p48_1_8_valid⟩,leaf_adv320B1Span9p48_1_9_valid⟩,leaf_adv320B1Span9p48_1_10_valid⟩,leaf_adv320B1Span9p48_1_11_valid⟩

theorem middlePrimal_replay_adv320B1Span9p48_1 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span9p48_1.orders model_adv320B1Span9p48_1.signs := by
    simpa only [model_adv320B1Span9p48_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span9p48_1.orders model_adv320B1Span9p48_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span9p48_1.orders model_adv320B1Span9p48_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span9p48_1.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span9p48_0_0_valid
    · exact cap_adv320B1Span9p48_0_4_valid
    · exact cap_adv320B1Span9p48_0_1_valid
    · exact cap_adv320B1Span9p48_0_2_valid
    · exact cap_adv320B1Span9p48_0_3_valid
    · exact cap_adv320B1Span9p48_0_8_valid
    · exact cap_adv320B1Span9p48_0_9_valid
    · exact cap_adv320B1Span9p48_1_7_valid
    · exact cap_adv320B1Span9p48_0_12_valid
  have hExtra : model_adv320B1Span9p48_1.extra.eval (chartPoint p X)≤model_adv320B1Span9p48_1.extra.bound := by
    simp only [model_adv320B1Span9p48_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span9p48_1.signs i (model_adv320B1Span9p48_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span9p48_1 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span9N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span9N128,support_adv320B1Span9p48_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span9p48_1 valid_adv320B1Span9p48_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (131/40 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]]]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span9p48_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span9p48_1 p ha hb X h

#print axioms solution
