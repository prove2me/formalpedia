-- Prove2me | solution 1 for Hlawka320.advB1Span3p84
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:05:08.640733+00:00
-- url     : https://prove2.me/submissions/8a4b1cf3-0ab6-4829-b1e6-332684b8787f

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
private def cap_adv320B1Span3p84_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_0_valid : cap_adv320B1Span3p84_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_1_valid : cap_adv320B1Span3p84_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_2_valid : cap_adv320B1Span3p84_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_3_valid : cap_adv320B1Span3p84_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_4_valid : cap_adv320B1Span3p84_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_5_valid : cap_adv320B1Span3p84_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_6_valid : cap_adv320B1Span3p84_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_7_valid : cap_adv320B1Span3p84_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_8_valid : cap_adv320B1Span3p84_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_9_valid : cap_adv320B1Span3p84_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_10_valid : cap_adv320B1Span3p84_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_11_valid : cap_adv320B1Span3p84_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_12_valid : cap_adv320B1Span3p84_0_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_0_13_valid : cap_adv320B1Span3p84_0_13.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_0_13) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p84_0 : ChartReplay 128 57 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 116648375675068386984218673600282915992150936007076492115863149979693110469381561912812747673483452547854418154058202068694543194357046545031897563279457002087426502949366730423137372546784840012400117840801540826841476257642131124849692843624536666320188562973213892347455853483384363678635428460296299247565032412659916800751306074215046465784795749679254655318600809204244233924900905267618079157050904499590925033260750611219459323045364826768997956270225376435575819193768657850621126642472722562406213551101161232483096484262295601151158746954733137069434627064182564535058600796087276407110222710697349381497817712341281205861191998307372763882671173161680356490511296307886945908165515633905095713898667128558925888099398389281232139410378835643847473918680741406907214982774015208844240376556302445721456800669109600317374230885360553441303923378124246709493254817396522448336373436069438546607510956409136695053557532628619549915017694312069107551238172269365716058658922142334938848418537016799287387982739338522023772895877766944128283878517134563876397533852190611518539828881409144232931018662247426200997156458411081269583116075901945015128395571513392081734413276090501906839597875722377365076070831101471364123788479612306050630206330862996585458834351265827383485600264857998711124474232752893615696645495520372613392644207811935384055665555101462025296683119596068780426476044286253365237447479137429282966215688876415857753102332566828540859298725389478160 j.val
  caps := ![cap_adv320B1Span3p84_0_0,cap_adv320B1Span3p84_0_1,cap_adv320B1Span3p84_0_2,cap_adv320B1Span3p84_0_3,cap_adv320B1Span3p84_0_4,cap_adv320B1Span3p84_0_5,cap_adv320B1Span3p84_0_6,cap_adv320B1Span3p84_0_7,cap_adv320B1Span3p84_0_8,cap_adv320B1Span3p84_0_9,cap_adv320B1Span3p84_0_10,cap_adv320B1Span3p84_0_11,cap_adv320B1Span3p84_0_12,cap_adv320B1Span3p84_0_13]
  extra := asRow 0 0

private def leaf_adv320B1Span3p84_0_0 : ReplayLeaf 57 14 := (decodeReplayLeaf 16 3547402198378872838896999745525661945741840704217947076092320717872926806856185016108540341806594509353489903936548152832462790761488229355728798591246939976790283248366342966692294526291053135067432107728599667542106208100125731422457836784025856 (-1021445359902542163/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_0_1 : ReplayLeaf 57 14 := (decodeReplayLeaf 16 3516070292529888676295079624136731764577981442279162814717726074891025764436383207105693582751566362597794054846627102785935756921739208894992817641297779731643410822538791360789465466461120906086171860183531055209099571243395280827278616043946240 (-253105897533226144281/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_0_2 : ReplayLeaf 57 14 := (decodeReplayLeaf 16 3478966621109824805856102562092090400375844832221503037644358129296871725812416624520310046248035923502218273101564355295769848709872399589628007204129760127036693118296307010156054648152438831936377717107319780972409754611077951340189135882662016 (-500869949231593269/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_0_3 : ReplayLeaf 57 14 := (decodeReplayLeaf 16 3467244824769312448445859311679510635501635785554258605956448481478029225974681848360543814781073316395524987687687759979836868763373889914373165490737717409785966052158858323924088179561511920422790606690510622802793873148708254881040919460806914 (-1996729412021578941/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_0_4 : ReplayLeaf 57 14 := (decodeReplayLeaf 16 2972812101556829987809511665584816753342790003434319291403978700302923900565515678780846695249042417112190411162970343149388230772464351646640998288042206334433357601797367958545017013048165726515294164417564524894304599933193720534163185903829250 (-855996859727088219/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_0_5 : ReplayLeaf 57 14 := (decodeReplayLeaf 16 3190948457789874545160532153378142667326190098605547504143674187997075065985704878824914127362838258671306527494204299745307392846743596180343520643970217553715271574729498736810338835127112602801939324847948692122170407013861214663442345928917250 (-18376148477548071/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_0_6 : ReplayLeaf 57 14 := (decodeReplayLeaf 16 3366586849161313699172698015147708480959022410387715087433107286827087563545825732505704835401163566196311747927621149587374153851368945694527809987543648724377391290264112246475956109182260977141530717499620699060628867510791815605321108242550914 (-15146579510823685551/3906250000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_0_7 : ReplayLeaf 57 14 := (decodeReplayLeaf 16 3505116646242657665831442004730383422501567534397512003855638947133821347673171678746180588155184107364091774507924447097190269362483260110865531642992020307079566073712151785018823587958624958716887327861301144145690051138919452853258123716890752 (-1009269578289024204183/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_0_8 : ReplayLeaf 57 14 := (decodeReplayLeaf 16 3521697237162503317733404156671252185438983142835038115446695481184365207746047642858395716439845142665451193914652828668614801480974527627725978512800881003088421031341521207116837254116914872809890147856557339980825384887586721266541346018300168 (-405617525657932088097/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_0_9 : ReplayLeaf 57 14 := (decodeReplayLeaf 16 3547165952711270020102557775534928961909926809546857411573337739991389008583416824761779517677558070928247309621293539202013635732074138408025765461886629713656171915619802807443718872344140226843742830505795985729708638568223133225192433895309837 (-40855092800136807/10000000000000000:ℚ) true)

private def tree_adv320B1Span3p84_0 : ChartTree 57 14 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.split 2 true
              (.split 1 true
                (.split 0 false
                  (.split 1 false
                    (.leaf leaf_adv320B1Span3p84_0_0)
                    (.leaf leaf_adv320B1Span3p84_0_1))
                  (.leaf leaf_adv320B1Span3p84_0_2))
                (.leaf leaf_adv320B1Span3p84_0_3))
              (.leaf leaf_adv320B1Span3p84_0_4))
            (.leaf leaf_adv320B1Span3p84_0_5))
          (.leaf leaf_adv320B1Span3p84_0_6))
        (.leaf leaf_adv320B1Span3p84_0_7))
      (.leaf leaf_adv320B1Span3p84_0_8))
    (.leaf leaf_adv320B1Span3p84_0_9)

private theorem support_adv320B1Span3p84_0 : ∀ j, ((model_adv320B1Span3p84_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p84_0_0_valid : leaf_adv320B1Span3p84_0_0.Valid model_adv320B1Span3p84_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p84_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_0_1_valid : leaf_adv320B1Span3p84_0_1.Valid model_adv320B1Span3p84_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p84_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_0_2_valid : leaf_adv320B1Span3p84_0_2.Valid model_adv320B1Span3p84_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span3p84_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_0_3_valid : leaf_adv320B1Span3p84_0_3.Valid model_adv320B1Span3p84_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p84_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_0_4_valid : leaf_adv320B1Span3p84_0_4.Valid model_adv320B1Span3p84_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p84_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_0_5_valid : leaf_adv320B1Span3p84_0_5.Valid model_adv320B1Span3p84_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv320B1Span3p84_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_0_6_valid : leaf_adv320B1Span3p84_0_6.Valid model_adv320B1Span3p84_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p84_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_0_7_valid : leaf_adv320B1Span3p84_0_7.Valid model_adv320B1Span3p84_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p84_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_0_8_valid : leaf_adv320B1Span3p84_0_8.Valid model_adv320B1Span3p84_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span3p84_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_0_9_valid : leaf_adv320B1Span3p84_0_9.Valid model_adv320B1Span3p84_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p84_0_9 (by decide +kernel)

private theorem valid_adv320B1Span3p84_0 : tree_adv320B1Span3p84_0.Valid model_adv320B1Span3p84_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p84_0_0_valid,leaf_adv320B1Span3p84_0_1_valid⟩,leaf_adv320B1Span3p84_0_2_valid⟩,leaf_adv320B1Span3p84_0_3_valid⟩,leaf_adv320B1Span3p84_0_4_valid⟩,leaf_adv320B1Span3p84_0_5_valid⟩,leaf_adv320B1Span3p84_0_6_valid⟩,leaf_adv320B1Span3p84_0_7_valid⟩,leaf_adv320B1Span3p84_0_8_valid⟩,leaf_adv320B1Span3p84_0_9_valid⟩

theorem middlePrimal_replay_adv320B1Span3p84_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p84_0.orders model_adv320B1Span3p84_0.signs := by
    simpa only [model_adv320B1Span3p84_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p84_0.orders model_adv320B1Span3p84_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p84_0.orders model_adv320B1Span3p84_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p84_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p84_0_0_valid
    · exact cap_adv320B1Span3p84_0_1_valid
    · exact cap_adv320B1Span3p84_0_2_valid
    · exact cap_adv320B1Span3p84_0_3_valid
    · exact cap_adv320B1Span3p84_0_4_valid
    · exact cap_adv320B1Span3p84_0_5_valid
    · exact cap_adv320B1Span3p84_0_6_valid
    · exact cap_adv320B1Span3p84_0_7_valid
    · exact cap_adv320B1Span3p84_0_8_valid
    · exact cap_adv320B1Span3p84_0_9_valid
    · exact cap_adv320B1Span3p84_0_10_valid
    · exact cap_adv320B1Span3p84_0_11_valid
    · exact cap_adv320B1Span3p84_0_12_valid
    · exact cap_adv320B1Span3p84_0_13_valid
  have hExtra : model_adv320B1Span3p84_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p84_0.extra.bound := by
    simp only [model_adv320B1Span3p84_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p84_0.signs i (model_adv320B1Span3p84_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p84_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p84_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p84_0 valid_adv320B1Span3p84_0

private def model_adv320B1Span3p84_1 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 111405760172346336819993633233272565256035067664979750485144200298552084896094195344828385389738552279023837744231713843223864104537788565140561601750811243 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p84_1_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 4026861244009038819643112033856335463213587496202396755372179042482384483285497948096763471095912424566050819983459934506262464638330344016342788189992912583635247766432601440667961033715507325508035328232495032331964841262059083747971970229157889 (-2042323522724521109/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p84_1 : ChartTree 6 0 :=
  .leaf leaf_adv320B1Span3p84_1_0

private theorem support_adv320B1Span3p84_1 : ∀ j, ((model_adv320B1Span3p84_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p84_1_0_valid : leaf_adv320B1Span3p84_1_0.Valid model_adv320B1Span3p84_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p84_1_0 (by decide +kernel)

private theorem valid_adv320B1Span3p84_1 : tree_adv320B1Span3p84_1.Valid model_adv320B1Span3p84_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p84_1_0_valid

theorem middlePrimal_replay_adv320B1Span3p84_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p84_1.orders model_adv320B1Span3p84_1.signs := by
    simpa only [model_adv320B1Span3p84_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p84_1.orders model_adv320B1Span3p84_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p84_1.orders model_adv320B1Span3p84_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p84_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p84_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p84_1.extra.bound := by
    simp only [model_adv320B1Span3p84_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p84_1.signs i (model_adv320B1Span3p84_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p84_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p84_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p84_1 valid_adv320B1Span3p84_1
private def cap_adv320B1Span3p84_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_2_2_valid : cap_adv320B1Span3p84_2_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_2_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_2_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_2_13_valid : cap_adv320B1Span3p84_2_13.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_2_13) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p84_2 : ChartReplay 128 93 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 21429612887669120496216727484903974696912227567238756047538990662227377646255093945310328808071106368678086683934342733582817580305677123199382639720668861894283593816205593978898957870138806173629350575642108589914842571700127062021862382264221368745627317352150742251833640548846034556625706220034466947921299225441341949267187750803181851527379824879906359893491818084564686089450075898961973719749191258958017887124036739212041365178005283508867582094388949607395959037216146625712018696615178188517136248821754758145826980219678910035148463296010404821690940072691660307399035449878469701773172674019732370335755064826427979409819566546457932474646078003904722809131662032447620266605855007967293718518631080090560837765388120895740275499589889275685500070356602889176299365474927421256654098832168322165036182821934573302467726911658501184034553242298786483270507931906001760337655118611514857420517633483625320411545954032950997891289449924819505238242407045391141564731805151518632674086147002712909188791095780709168731388739352365194948767190547816672049427437686311973739450062649929788263101656938238395161045482779767760881931006277799022854467106110395874873976286344803551234631978314721785863353432535900609349946788999448046355615894476759905932925811271312762064958718236125009459152376784949112055950564797471675249400480088436940814139232114204632030820894738535646573849638333295747230542644789089146162042435525845000188663574025754650664476266365813379306769269285358046031230858255628708058192001795968110376247794885345879453244128632213413685286924600158966591971169699330701653528396821579989665133085569162251238940492437949213268103540032783417607363365811402706881309641660505953039427414107621856663041588525754091792698509173535517305876866676913021814900489714646854566773270810783838362407584902387463496252840865762495595824151997453225266104275509723801553056548492184697290885406337744510186019867210776300315478657916850541734212287048856729035150644638181541685623716138651275945793295992018570602621833746996946664288197584311187106869464440585465115680917181121805829427832816841194533497697745076806940773116092770159960592475503441345457407768830106264786979329334668364403179143738930053556307138952117232237874524248222168018378848783270029600700419970410537796320970514376531933109397154386352394131704739183218491157383017395254477927563375314836601982379252318 j.val
  caps := ![cap_adv320B1Span3p84_0_2,cap_adv320B1Span3p84_0_1,cap_adv320B1Span3p84_2_2,cap_adv320B1Span3p84_0_0,cap_adv320B1Span3p84_0_3,cap_adv320B1Span3p84_0_4,cap_adv320B1Span3p84_0_5,cap_adv320B1Span3p84_0_6,cap_adv320B1Span3p84_0_7,cap_adv320B1Span3p84_0_10,cap_adv320B1Span3p84_0_11,cap_adv320B1Span3p84_0_8,cap_adv320B1Span3p84_0_12,cap_adv320B1Span3p84_2_13]
  extra := asRow 0 0

private def leaf_adv320B1Span3p84_2_0 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3546596566791337586922951932386036186955243695225939199573595578226164565067722694563674409640607741073454367094202231631912475659554566709143145929304628934870495822421766827152393308090277988047346995799067177116582644288584875462951352481841408 (-2042426799964495221/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_1 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3446369068818230117619579949509809388358349338703410394205273256384899788151266876044937590758368340876574472891635444950603628555370943756704601988604900513714168915112905481286035346085337076535207010608669699098395925487250580732426674530701442 (-198470741156241477/50000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_2 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3523581810788527387880967239225941694108063430882419065836118419705562458281040007616663704168258323662297802337823975319649626524173631155658236794516344284545738207071886067940239085639084126202571988940231983263263534371416689592209157568823552 (-2029172946862578333/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_3 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3484295640941333172238025528443935869208144260770982347077494388285087406603203997317950437476362827214935052993219868967587802747949887237154606826364956789594304013700126733290167343690636056829990190118449375181094848329112648403092538824835202 (-401309741014659789/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_4 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3466137830185728878642836857290641205559869411554207256249172442387853486244642633541714330766832635217453218033511415789758321428272769485606246765084630703556940786946185352767478679132074254331327090892230584154327576659182108881125947611631872 (-399218378837886855189/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_5 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3206777282176276462170463407762874832409910067736597788528463466569181892118702629306865129238001020085870810635744783636322246932770687163985333979170660461652598794432067739270915876185568042868425162421396368092621263589495027645697490833064066 (-36934607951655957/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_6 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3353781448381595276824983787069800741697291383575397291018448169386004512809497514215843474919575965224401236747107349245635644559989946176183606450435267520086781561026700978438879690256907132453548236427395302782677114935393645790989333010022665 (-1931387729196605247/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_7 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3542814083510423700184960711003440192051431691894152215774821579755873015194582161566813202965486534710479141876706429641169685812233278548178680736900978110700507928409121887905795475524139825577560510718375802638581972267495909742683437358350601 (-1020124262639630559/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_8 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3512642412172760274036849260970475688603023847332584902527333350123558553405843008089765388880384438775139108531580556234159502671191405465731618982572064723308721303228387880700997687015586306719840800882692965970492955383573511497152780436734208 (-404574622301990793/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_9 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3324785691807943026619762333458491678500665701602558683217476622299786309579959295054496981033711044353375454130661863191548234058633035309997811054299688110665740886111178104053518115232812901032798533931120577147333614902280294265257721873506434 (-478672375412586333/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_10 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3491926089488646595863894609290108744324400743085514341094462718427897102195518569319298095627095857094594284176116385673873508949694105440044482484574111508789505879747438249237126413712780343025753318836329409408534694051479301740727668157153545 (-2010942928353540459/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_11 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3502322279350516239494238511563375327347117741301605780151898052122173788338213794399725240615810440667848854457586173869714698580456605215125097469104260653397235884790306561696212549521671413809124448467759114700965083889154343475263647108006144 (-10084649785338957249/2500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_12 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3452026514407489752531578680884834500289529917363125898804562226930439030800015041541189723998410549534023211294667917958317736706950453697076910368450638437607269679750247804538348626001355562818896763025641518218367378724017231124273332702789888 (-124748073549065257923/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_13 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3018578721884047890445116024554970421387422254337503133541495958812313472307741701112068219939999420375506369958120699241036955535610130916387196318710335642010229706065865150999154604481689671070267552932112533568489774538603211325436452488249600 (-2034721579928032892793/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_14 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3481734628507410827465406357022692152275816615448431879118562045418282299159610748491305386646009428526220667253259540605206876510540093598197036952821426188386171711605321710211106412731651973790623869437629246208163425813574768518588461114896513 (-2005073841083448129/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_15 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3386000486666397862675294210137332654628182669491894563066638405930953837504653133789899417414204338553183345744081792856512794447301631992927414390250522681168142080871539688376170648266216779075223944540177634772809925544206209434911383339651200 (-1003165287532156949757/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_2_16 : ReplayLeaf 93 14 := (decodeReplayLeaf 16 3015207988494364131049903147614960600131631058318699687941843361394516896056752364938100812680791119881279659375196977921473234593644226969848258471367169083723775181129745153890281121284245531671817801561547657211895120718595592719063314932617485 (-253996353249498825837/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p84_2 : ChartTree 93 14 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 1 true
            (.split 0 true
              (.split 2 true
                (.split 1 false
                  (.split 2 false
                    (.split 1 true
                      (.leaf leaf_adv320B1Span3p84_2_0)
                      (.leaf leaf_adv320B1Span3p84_2_1))
                    (.leaf leaf_adv320B1Span3p84_2_2))
                  (.leaf leaf_adv320B1Span3p84_2_3))
                (.leaf leaf_adv320B1Span3p84_2_4))
              (.leaf leaf_adv320B1Span3p84_2_5))
            (.leaf leaf_adv320B1Span3p84_2_6))
          (.leaf leaf_adv320B1Span3p84_2_7))
        (.split 0 true
          (.leaf leaf_adv320B1Span3p84_2_8)
          (.leaf leaf_adv320B1Span3p84_2_9)))
      (.split 2 false
        (.leaf leaf_adv320B1Span3p84_2_10)
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv320B1Span3p84_2_11)
            (.split 1 true
              (.leaf leaf_adv320B1Span3p84_2_12)
              (.leaf leaf_adv320B1Span3p84_2_13)))
          (.leaf leaf_adv320B1Span3p84_2_14))))
    (.split 0 true
      (.leaf leaf_adv320B1Span3p84_2_15)
      (.leaf leaf_adv320B1Span3p84_2_16))

private theorem support_adv320B1Span3p84_2 : ∀ j, ((model_adv320B1Span3p84_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p84_2_0_valid : leaf_adv320B1Span3p84_2_0.Valid model_adv320B1Span3p84_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_adv320B1Span3p84_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_1_valid : leaf_adv320B1Span3p84_2_1.Valid model_adv320B1Span3p84_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span3p84_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_2_valid : leaf_adv320B1Span3p84_2_2.Valid model_adv320B1Span3p84_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span3p84_2_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_3_valid : leaf_adv320B1Span3p84_2_3.Valid model_adv320B1Span3p84_2 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span3p84_2_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_4_valid : leaf_adv320B1Span3p84_2_4.Valid model_adv320B1Span3p84_2 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span3p84_2_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_5_valid : leaf_adv320B1Span3p84_2_5.Valid model_adv320B1Span3p84_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p84_2_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_6_valid : leaf_adv320B1Span3p84_2_6.Valid model_adv320B1Span3p84_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span3p84_2_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_7_valid : leaf_adv320B1Span3p84_2_7.Valid model_adv320B1Span3p84_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span3p84_2_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_8_valid : leaf_adv320B1Span3p84_2_8.Valid model_adv320B1Span3p84_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) leaf_adv320B1Span3p84_2_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_9_valid : leaf_adv320B1Span3p84_2_9.Valid model_adv320B1Span3p84_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_adv320B1Span3p84_2_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_10_valid : leaf_adv320B1Span3p84_2_10.Valid model_adv320B1Span3p84_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false) leaf_adv320B1Span3p84_2_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_11_valid : leaf_adv320B1Span3p84_2_11.Valid model_adv320B1Span3p84_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p84_2_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_12_valid : leaf_adv320B1Span3p84_2_12.Valid model_adv320B1Span3p84_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p84_2_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_13_valid : leaf_adv320B1Span3p84_2_13.Valid model_adv320B1Span3p84_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_adv320B1Span3p84_2_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_14_valid : leaf_adv320B1Span3p84_2_14.Valid model_adv320B1Span3p84_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true).bisect 0 true true) leaf_adv320B1Span3p84_2_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_15_valid : leaf_adv320B1Span3p84_2_15.Valid model_adv320B1Span3p84_2 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p84_2_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_2_16_valid : leaf_adv320B1Span3p84_2_16.Valid model_adv320B1Span3p84_2 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p84_2_16 (by decide +kernel)

private theorem valid_adv320B1Span3p84_2 : tree_adv320B1Span3p84_2.Valid model_adv320B1Span3p84_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p84_2_0_valid,leaf_adv320B1Span3p84_2_1_valid⟩,leaf_adv320B1Span3p84_2_2_valid⟩,leaf_adv320B1Span3p84_2_3_valid⟩,leaf_adv320B1Span3p84_2_4_valid⟩,leaf_adv320B1Span3p84_2_5_valid⟩,leaf_adv320B1Span3p84_2_6_valid⟩,leaf_adv320B1Span3p84_2_7_valid⟩,⟨leaf_adv320B1Span3p84_2_8_valid,leaf_adv320B1Span3p84_2_9_valid⟩⟩,⟨leaf_adv320B1Span3p84_2_10_valid,⟨⟨leaf_adv320B1Span3p84_2_11_valid,⟨leaf_adv320B1Span3p84_2_12_valid,leaf_adv320B1Span3p84_2_13_valid⟩⟩,leaf_adv320B1Span3p84_2_14_valid⟩⟩⟩,⟨leaf_adv320B1Span3p84_2_15_valid,leaf_adv320B1Span3p84_2_16_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p84_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p84_2.orders model_adv320B1Span3p84_2.signs := by
    simpa only [model_adv320B1Span3p84_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p84_2.orders model_adv320B1Span3p84_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p84_2.orders model_adv320B1Span3p84_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p84_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p84_0_2_valid
    · exact cap_adv320B1Span3p84_0_1_valid
    · exact cap_adv320B1Span3p84_2_2_valid
    · exact cap_adv320B1Span3p84_0_0_valid
    · exact cap_adv320B1Span3p84_0_3_valid
    · exact cap_adv320B1Span3p84_0_4_valid
    · exact cap_adv320B1Span3p84_0_5_valid
    · exact cap_adv320B1Span3p84_0_6_valid
    · exact cap_adv320B1Span3p84_0_7_valid
    · exact cap_adv320B1Span3p84_0_10_valid
    · exact cap_adv320B1Span3p84_0_11_valid
    · exact cap_adv320B1Span3p84_0_8_valid
    · exact cap_adv320B1Span3p84_0_12_valid
    · exact cap_adv320B1Span3p84_2_13_valid
  have hExtra : model_adv320B1Span3p84_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p84_2.extra.bound := by
    simp only [model_adv320B1Span3p84_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p84_2.signs i (model_adv320B1Span3p84_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p84_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p84_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p84_2 valid_adv320B1Span3p84_2
private def cap_adv320B1Span3p84_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_3_0_valid : cap_adv320B1Span3p84_3_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_3_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_3_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_3_2_valid : cap_adv320B1Span3p84_3_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_3_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_3_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_3_3_valid : cap_adv320B1Span3p84_3_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_3_3) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_3_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_3_4_valid : cap_adv320B1Span3p84_3_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_3_4) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p84_3_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span3p84_3_5_valid : cap_adv320B1Span3p84_3_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p84_3_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p84_3 : ChartReplay 128 72 20 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 4555799171811624935591237352885419534736451368963514218345832472581059794235404121690909831372990201331940165889707341031192890492470203831611201463464755903272602632353858349311787416193127267048651567730591343225556232123499803688335115634833695357554413409249727533002626966492936271121451581677193982067046760473779815796862098793128345338079871823551264317673404581022568556449449051228583705324925950006631169596592382761188784973722102204877283494619008530038691956916519727441534543134594113529718615358004346959236327696891205103635218237365442957177279886595544733161422256097868701136526325247779107894258830221534103484816763195785755366458056014477962240879450711121566686317533268050524943728787774712164220087380084194493181057844465803466199323436980241792934974399672980829617424566301998299496661150077081503444549757450514414987037351910977169028971991080150756358867798426162771349818270562743474888634365484624382569134143855670509434300237658842200514705383657088709328986334496571478077450816507881168095283668743676483353872862299137249419694859459074668149363923474692790189689932029769883344909157141670392675037942037480599380831820894236272322360114228265707276124963496736623682528921192949745649673686346016462879314504405391706170113492763838979464921024515142835251301054866363792423302168832593853216409917012095179562041353501634600237218545087829316331724558287658445066085291112075399160703062305700621908836019486041217280659383485172984911643791270734660111007457041218262353861367288299203653631656391895211558409167028426839728861940158365293084961824203422759116557226122633296713597644838299274737323444434408671479762465508330154232606464570941874312212975117390388150932306275514822078046300954543273623428130904509663345417701208004828535285143758780651496807836901353611095347592773604416468666024411472805760539890783 j.val
  caps := ![cap_adv320B1Span3p84_3_0,cap_adv320B1Span3p84_0_1,cap_adv320B1Span3p84_3_2,cap_adv320B1Span3p84_3_3,cap_adv320B1Span3p84_3_4,cap_adv320B1Span3p84_3_5,cap_adv320B1Span3p84_2_2,cap_adv320B1Span3p84_0_0,cap_adv320B1Span3p84_0_4,cap_adv320B1Span3p84_0_2,cap_adv320B1Span3p84_0_3,cap_adv320B1Span3p84_0_5,cap_adv320B1Span3p84_0_6,cap_adv320B1Span3p84_0_7,cap_adv320B1Span3p84_0_10,cap_adv320B1Span3p84_0_8,cap_adv320B1Span3p84_0_11,cap_adv320B1Span3p84_0_9,cap_adv320B1Span3p84_0_12,cap_adv320B1Span3p84_0_13]
  extra := asRow 0 0

private def leaf_adv320B1Span3p84_3_0 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3547362997747148496272794344107780362865362284287670013966284235722604311070152537112912764136997634356990024933041128777581632387677290651318609686769742579712686870816754374584369527348123116195065920301639462136190937920973845639412116776780032 (-2042868106504599147/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_1 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3514681053397887851869446793386377324039405138544294368183819472550254111263762245836423816914449753714526704389802127697369116792391288364469425955212390325239662455311538651681373916742003132528254281035801410954975571224104815715181208917672066 (-2024047178554168029/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_2 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3516643924099635480547345676343039567372894274716504641572395024366650478699023837941404691961241232848354465070814818260713426206994935362472367799066171560650922724439516515471999092647525331527543777161450573451115937903252577264747764256051328 (-2025177532896790269/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_3 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3544588739086030601612227405403574683571468547316341317042692591422658112533791205117758880382743917877250796997749371628197472976247240407514895374409606884844031416312146152414236001321421979985261724173676203488893489505418116853625610234462465 (-127579407493731153219/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_4 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3538290981782695218737459064159964237562863886661437428119310256885958743571182012442512824308429349862386961895298379873198238000100840891794173338771013469968158420244233282356649567276608457159903218242395253877745343906687423464155233294450945 (-254705465374786361937/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_5 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3448263878888286505612251510306435901596449659590230808242336280376994960075549509425823874089646903677635575211767523519861783532218011124665296707697620464653939118095829343378268109292145531921085541095795203376166484291669070512862886372606209 (-31028102625699592521/7812500000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_6 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3414348091399630025803510053263800218404128116368352557462841577263828398834957012082884715415880614298392414942049801251218542964143168143054586226974633378186425653669519447176812023972603571840508911208075415460851588114789205086984283891298434 (-196626702774531543/50000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_7 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3470412392094243652162311179698763244822318895362238501490235813306682716165299609813446186768341980817596463458640992966460028374322960279998980276731309130803653846861061104994532454940046372869814907777026563763935833111113616160374805160493319 (-999276795484381821/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_8 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3529927702821049977687759700064367153656214994246782088610981167596076854156624795149221722108120257844878252044644122680726712110511751720587734269942547951174578432475281930661638452752722900720671172857975811032993450385610745029917302640050439 (-1016413727205440991/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_9 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3447340957968754611032632549867614079829494434472561515261848002491211097551155582086454241787722541232731731869668598056045562182316430712310997950619714209854854036880681269672668499871904056003402526741569807568835943107620793854496084915036288 (-397053415394178039/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_10 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3505631828498391318565272090047535920557102794648655261689128805309738252241631790133256133107775630756670414728690217672390652493527134933884549865484582300875965566635596715643627266136816246276855413109966969600904962243835293756178999913185545 (-2018835829355023803/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_11 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3297854154546031176610045356670203660087881515085040298834153863883598745635095475011876038027757732914934639758185678184593665629040323653328920590743767386191007905853010554670652312817215434185982203355207656034480724972662240270728842160283778 (-1899180092578326321/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_12 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3244752509967194385515861901215766362189832892653683484291275666009313489313248781616464560059812637748038160912642091342259775323647297769451826038872044266597588404126856927758810843407479995065221473622307443625634976837805554655895336861769858 (-1868599709575919097/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_13 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3422679280541816556547510735398555410557088404552780347028512637106486106468456905902561803305813315903311979784398811742871187453475527992194196288635887646049440135885403610051966713399631365262534403730168690409740650922922870696337808052945166 (-1971064853032293447/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_14 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3535011803356807022710902924143103673033205670386972538426024874001834127015440731761281024503704046993977628172425658845191412958220220658741502922594193622941420004902115324470464466635766091279634325735052225222278634971759459591357377028522254 (-2035755357489628209/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_15 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3445053750877482369445503543355313075615852606320645539003324448473876154308082998120457318767473866814745991843080733100347736946508802362127338101855648227808723194175036613028865865579908348166036332044574736284522067098337426524710033441828992 (-991974948273387909/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_3_16 : ReplayLeaf 72 20 := (decodeReplayLeaf 16 3526390685821447118881267223340749463851389998254150966642307819326726334940616064901355422244216817049813333259310620505016476576661841327915379065444438503900626076441116024270851592794325533723848495462377820684990511245251759558673986982695046 (-20307905169851019/5000000000000000:ℚ) true)

private def tree_adv320B1Span3p84_3 : ChartTree 72 20 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 1 true
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.split 1 false
                      (.split 0 true
                        (.split 1 true
                          (.split 2 true
                            (.split 2 false
                              (.split 0 false
                                (.split 0 true
                                  (.leaf leaf_adv320B1Span3p84_3_0)
                                  (.leaf leaf_adv320B1Span3p84_3_1))
                                (.leaf leaf_adv320B1Span3p84_3_2))
                              (.leaf leaf_adv320B1Span3p84_3_3))
                            (.leaf leaf_adv320B1Span3p84_3_4))
                          (.leaf leaf_adv320B1Span3p84_3_5))
                        (.leaf leaf_adv320B1Span3p84_3_6))
                      (.leaf leaf_adv320B1Span3p84_3_7))
                    (.leaf leaf_adv320B1Span3p84_3_8))
                  (.leaf leaf_adv320B1Span3p84_3_9))
                (.leaf leaf_adv320B1Span3p84_3_10))
              (.leaf leaf_adv320B1Span3p84_3_11))
            (.leaf leaf_adv320B1Span3p84_3_12))
          (.leaf leaf_adv320B1Span3p84_3_13))
        (.leaf leaf_adv320B1Span3p84_3_14))
      (.leaf leaf_adv320B1Span3p84_3_15))
    (.leaf leaf_adv320B1Span3p84_3_16)

private theorem support_adv320B1Span3p84_3 : ∀ j, ((model_adv320B1Span3p84_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p84_3_0_valid : leaf_adv320B1Span3p84_3_0.Valid model_adv320B1Span3p84_3 (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) leaf_adv320B1Span3p84_3_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_1_valid : leaf_adv320B1Span3p84_3_1.Valid model_adv320B1Span3p84_3 (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p84_3_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_2_valid : leaf_adv320B1Span3p84_3_2.Valid model_adv320B1Span3p84_3 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=(((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv320B1Span3p84_3_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_3_valid : leaf_adv320B1Span3p84_3_3.Valid model_adv320B1Span3p84_3 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p84_3_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_4_valid : leaf_adv320B1Span3p84_3_4.Valid model_adv320B1Span3p84_3 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span3p84_3_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_5_valid : leaf_adv320B1Span3p84_3_5.Valid model_adv320B1Span3p84_3 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p84_3_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_6_valid : leaf_adv320B1Span3p84_3_6.Valid model_adv320B1Span3p84_3 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p84_3_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_7_valid : leaf_adv320B1Span3p84_3_7.Valid model_adv320B1Span3p84_3 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p84_3_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_8_valid : leaf_adv320B1Span3p84_3_8.Valid model_adv320B1Span3p84_3 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span3p84_3_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_9_valid : leaf_adv320B1Span3p84_3_9.Valid model_adv320B1Span3p84_3 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span3p84_3_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_10_valid : leaf_adv320B1Span3p84_3_10.Valid model_adv320B1Span3p84_3 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span3p84_3_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_11_valid : leaf_adv320B1Span3p84_3_11.Valid model_adv320B1Span3p84_3 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p84_3_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_12_valid : leaf_adv320B1Span3p84_3_12.Valid model_adv320B1Span3p84_3 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p84_3_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_13_valid : leaf_adv320B1Span3p84_3_13.Valid model_adv320B1Span3p84_3 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p84_3_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_14_valid : leaf_adv320B1Span3p84_3_14.Valid model_adv320B1Span3p84_3 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span3p84_3_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_15_valid : leaf_adv320B1Span3p84_3_15.Valid model_adv320B1Span3p84_3 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span3p84_3_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_3_16_valid : leaf_adv320B1Span3p84_3_16.Valid model_adv320B1Span3p84_3 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span3p84_3_16 (by decide +kernel)

private theorem valid_adv320B1Span3p84_3 : tree_adv320B1Span3p84_3.Valid model_adv320B1Span3p84_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p84_3_0_valid,leaf_adv320B1Span3p84_3_1_valid⟩,leaf_adv320B1Span3p84_3_2_valid⟩,leaf_adv320B1Span3p84_3_3_valid⟩,leaf_adv320B1Span3p84_3_4_valid⟩,leaf_adv320B1Span3p84_3_5_valid⟩,leaf_adv320B1Span3p84_3_6_valid⟩,leaf_adv320B1Span3p84_3_7_valid⟩,leaf_adv320B1Span3p84_3_8_valid⟩,leaf_adv320B1Span3p84_3_9_valid⟩,leaf_adv320B1Span3p84_3_10_valid⟩,leaf_adv320B1Span3p84_3_11_valid⟩,leaf_adv320B1Span3p84_3_12_valid⟩,leaf_adv320B1Span3p84_3_13_valid⟩,leaf_adv320B1Span3p84_3_14_valid⟩,leaf_adv320B1Span3p84_3_15_valid⟩,leaf_adv320B1Span3p84_3_16_valid⟩

theorem middlePrimal_replay_adv320B1Span3p84_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p84_3.orders model_adv320B1Span3p84_3.signs := by
    simpa only [model_adv320B1Span3p84_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p84_3.orders model_adv320B1Span3p84_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p84_3.orders model_adv320B1Span3p84_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p84_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p84_3_0_valid
    · exact cap_adv320B1Span3p84_0_1_valid
    · exact cap_adv320B1Span3p84_3_2_valid
    · exact cap_adv320B1Span3p84_3_3_valid
    · exact cap_adv320B1Span3p84_3_4_valid
    · exact cap_adv320B1Span3p84_3_5_valid
    · exact cap_adv320B1Span3p84_2_2_valid
    · exact cap_adv320B1Span3p84_0_0_valid
    · exact cap_adv320B1Span3p84_0_4_valid
    · exact cap_adv320B1Span3p84_0_2_valid
    · exact cap_adv320B1Span3p84_0_3_valid
    · exact cap_adv320B1Span3p84_0_5_valid
    · exact cap_adv320B1Span3p84_0_6_valid
    · exact cap_adv320B1Span3p84_0_7_valid
    · exact cap_adv320B1Span3p84_0_10_valid
    · exact cap_adv320B1Span3p84_0_8_valid
    · exact cap_adv320B1Span3p84_0_11_valid
    · exact cap_adv320B1Span3p84_0_9_valid
    · exact cap_adv320B1Span3p84_0_12_valid
    · exact cap_adv320B1Span3p84_0_13_valid
  have hExtra : model_adv320B1Span3p84_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p84_3.extra.bound := by
    simp only [model_adv320B1Span3p84_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p84_3.signs i (model_adv320B1Span3p84_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p84_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p84_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p84_3 valid_adv320B1Span3p84_3
private def model_adv320B1Span3p84_4 : ChartReplay 128 24 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1250209744323749157958683226680962638460090273103709089846743649184727579469950446148379083912177265042354843573784598781233637259029884694393723430497082340191535501970529513544208243980889903650155073642933309426016302801803042926920888252931907060706497967850697038199138248102141190335784004170659629650706958953604673289614413781224058159524181477183829671567320656831382412001086546906872337423200144177640662268626746109337508816532656569444214903762381915006535728639844098028688301806835526674028720554337098007718750930801322902995610254019726773281292568595577335777943707535098264027907026168237344227657522798 j.val
  caps := ![cap_adv320B1Span3p84_0_2,cap_adv320B1Span3p84_0_7,cap_adv320B1Span3p84_0_10,cap_adv320B1Span3p84_0_8,cap_adv320B1Span3p84_0_9]
  extra := asRow 0 0

private def leaf_adv320B1Span3p84_4_0 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 4415585283243792146435976845260346605099144508272207754133238407183578553538855450306170648560378490331612378691409698138420559069234989814271011349681148717500443676519093219848272842096360359371723289078932223335412488868045992512454515621069056 (-2042958281176684403/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_4_1 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 3161388863292673518907753097597482774754917502228515636944107359992860596311386917433303397806632490105358368946962107371003861962284542833367729399599783992474347875988827857125401625372818645487383370335771572241961635160673180376386149219836034 (-1820591955884108547/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_4_2 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 3187965459020690758963756361421589288681859114109907183603299608861169189469550152842561739960271597380804570173207894744270458142282861461042103618098798093538434509911188776044462046419300198086004668580580771047664133449900926546418495705546882 (-18358970241788661/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_4_3 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 3187605334147452550569503795610968333051651060721189764155937964776379573626202647868300620881550365595865249559732743352379602184283703213846749597525671993704513162579683786410021253946989343524821163326451585067096111481578347582154856701591810 (-1835689611156038109/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_4_4 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 3309398310814542604055529193669221807950555862308810960033345822052310592008917511120280473422001002447677818992543418605236645423116525618838518830241108709067375171723911935439733763026602478664611120228789970194255934780200954428348934706659586 (-1905828171059383329/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_4_5 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 3309574440164523577270694570060174697088059298975181908536414790937875839530032166720354865930304300927419365781094290247748057993655589007054614266268506510577231563923313603540461400967584336529818120021881564836443895961214842427105339204264064 (-1905929587364270103/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p84_4_6 : ReplayLeaf 24 5 := (decodeReplayLeaf 16 3325370158901143292903520234001254385280025054484155537435774799199673259773887250465959815771158333866796303329028803290193137808686721380115685946886802049558792969624747993023496738631507647936016423811145172966982067931950985768607940444602496 (-239378260858292643/62500000000000000:ℚ) true)

private def tree_adv320B1Span3p84_4 : ChartTree 24 5 :=
  .split 2 false
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 0 true
            (.split 2 true
              (.leaf leaf_adv320B1Span3p84_4_0)
              (.leaf leaf_adv320B1Span3p84_4_1))
            (.leaf leaf_adv320B1Span3p84_4_2))
          (.leaf leaf_adv320B1Span3p84_4_3))
        (.leaf leaf_adv320B1Span3p84_4_4))
      (.leaf leaf_adv320B1Span3p84_4_5))
    (.leaf leaf_adv320B1Span3p84_4_6)

private theorem support_adv320B1Span3p84_4 : ∀ j, ((model_adv320B1Span3p84_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p84_4_0_valid : leaf_adv320B1Span3p84_4_0.Valid model_adv320B1Span3p84_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false) leaf_adv320B1Span3p84_4_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_4_1_valid : leaf_adv320B1Span3p84_4_1.Valid model_adv320B1Span3p84_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span3p84_4_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_4_2_valid : leaf_adv320B1Span3p84_4_2.Valid model_adv320B1Span3p84_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p84_4_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_4_3_valid : leaf_adv320B1Span3p84_4_3.Valid model_adv320B1Span3p84_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p84_4_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_4_4_valid : leaf_adv320B1Span3p84_4_4.Valid model_adv320B1Span3p84_4 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p84_4_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_4_5_valid : leaf_adv320B1Span3p84_4_5.Valid model_adv320B1Span3p84_4 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_4) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) leaf_adv320B1Span3p84_4_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p84_4_6_valid : leaf_adv320B1Span3p84_4_6.Valid model_adv320B1Span3p84_4 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p84_4) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv320B1Span3p84_4_6 (by decide +kernel)

private theorem valid_adv320B1Span3p84_4 : tree_adv320B1Span3p84_4.Valid model_adv320B1Span3p84_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p84_4_0_valid,leaf_adv320B1Span3p84_4_1_valid⟩,leaf_adv320B1Span3p84_4_2_valid⟩,leaf_adv320B1Span3p84_4_3_valid⟩,leaf_adv320B1Span3p84_4_4_valid⟩,leaf_adv320B1Span3p84_4_5_valid⟩,leaf_adv320B1Span3p84_4_6_valid⟩

theorem middlePrimal_replay_adv320B1Span3p84_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p84_4.orders model_adv320B1Span3p84_4.signs := by
    simpa only [model_adv320B1Span3p84_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p84_4.orders model_adv320B1Span3p84_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p84_4.orders model_adv320B1Span3p84_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p84_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p84_0_2_valid
    · exact cap_adv320B1Span3p84_0_7_valid
    · exact cap_adv320B1Span3p84_0_10_valid
    · exact cap_adv320B1Span3p84_0_8_valid
    · exact cap_adv320B1Span3p84_0_9_valid
  have hExtra : model_adv320B1Span3p84_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p84_4.extra.bound := by
    simp only [model_adv320B1Span3p84_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p84_4.signs i (model_adv320B1Span3p84_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p84_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p84_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p84_4 valid_adv320B1Span3p84_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p84_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p84_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p84_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p84_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p84_4 p ha hb X h

#print axioms solution
