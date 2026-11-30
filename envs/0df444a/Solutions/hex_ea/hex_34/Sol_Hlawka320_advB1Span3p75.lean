-- Prove2me | solution 1 for Hlawka320.advB1Span3p75
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:46:49.736001+00:00
-- url     : https://prove2.me/submissions/7d1c8c9f-ba48-4143-bda6-8e9c4438d798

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
private def cap_adv320B1Span3p75_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_0_valid : cap_adv320B1Span3p75_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_1_valid : cap_adv320B1Span3p75_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_2_valid : cap_adv320B1Span3p75_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_3_valid : cap_adv320B1Span3p75_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_4_valid : cap_adv320B1Span3p75_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_5_valid : cap_adv320B1Span3p75_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_6_valid : cap_adv320B1Span3p75_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_7_valid : cap_adv320B1Span3p75_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_8_valid : cap_adv320B1Span3p75_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_9_valid : cap_adv320B1Span3p75_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_10_valid : cap_adv320B1Span3p75_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_11_valid : cap_adv320B1Span3p75_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_12_valid : cap_adv320B1Span3p75_0_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_13_valid : cap_adv320B1Span3p75_0_13.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_13) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_0_14 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_0_14_valid : cap_adv320B1Span3p75_0_14.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_0_14) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p75_0 : ChartReplay 128 61 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2888697525604037707546321357056866082729962305167337743451917728198378106777034534391435795770527410776796552153391281434917694062938199292494646559050248851479005491838349903271138311852561315944414619143355706585692940261912572430939390394752581895496245014554429549521489659827838759351617599104182812883426006734026830736055391074706348975188977850603069740472591536423498407899423930356710236650619299837287336735407280992835550555294626391627556205968285211044763152524587021812067261857946602783787706826748802191166142530418970616724599868144873149514637779134032098015969290060595586064876232174640843390231210931290076180825845322800703694460462796193746229146676435383144095655570506337342344723147955663370971500723274097494840230719642706928916449668229681087479023357847698033073036155490357428702439279815227837687570486563970216446873668395859841154302867685494859147659870565987679762499974793694942035322069893530242439544753377474540560898360612626639239001877965961206889929843337666159610516413571693934304137726686922095252719710212916072672070658636852121471267435555264571521734487661364436301276842824528487683744798952267188534337424139280184517925921612569984873334571438778577301858620651504145794726464387190086355441100140861856046497601824455064310636938750086252219476955855894573852717965174585381415805687592075900072087132507302588676904134176763525721754675571228863299855092379086418312742014104911955432796676670141346014639880917052786306044964763544174565365272517495773614108999159237326385743018107865109869258742584484599810019191318005 j.val
  caps := ![cap_adv320B1Span3p75_0_0,cap_adv320B1Span3p75_0_1,cap_adv320B1Span3p75_0_2,cap_adv320B1Span3p75_0_3,cap_adv320B1Span3p75_0_4,cap_adv320B1Span3p75_0_5,cap_adv320B1Span3p75_0_6,cap_adv320B1Span3p75_0_7,cap_adv320B1Span3p75_0_8,cap_adv320B1Span3p75_0_9,cap_adv320B1Span3p75_0_10,cap_adv320B1Span3p75_0_11,cap_adv320B1Span3p75_0_12,cap_adv320B1Span3p75_0_13,cap_adv320B1Span3p75_0_14]
  extra := asRow 0 0

private def leaf_adv320B1Span3p75_0_0 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3547032279859436345107126040084328839759217297003557938232934946086154025366869951169336547967995801598989677556109120508950500388835693302122668703627252866447979545130659222887198855905759323162234817785901992578408551960587190965783924090839168 (-408535549170478773/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_1 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3541033358999806095033411205227362174963316246472586180738383556919544562182164713087359944693992119795167780852880514821693761954635080549729874933059699247823030299791877219429513018845394047417770112997989487824540702682502984204572031225237632 (-2039222984425128447/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_2 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3541822424738984143818310879322001131268230968539006900541343970395426812916501285674675647288433887986425472209546037238680633690560717447267887264974104320661135828178044647364527677997639674758179647166002062217821633054559968679707806952595712 (-1019838725140301603571/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_3 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3506607624688622365727028637290585134254995569131418263339457177651547723674234428499220399657147537676681212533901561207117686720786705189165511225593067005723169482388191361002193952156071560626606573128324746097049482559792091398108079820910720 (-1009698894079658451/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_4 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3497933918398808050009542310138920968441368254930596912000380748717611906394522671737935658021607236487345085063827331968947070600980317796687310895933295080824767990047709067307028291808087689577072041181697564271912002609660878141626013670113410 (-31475042710928884251/7812500000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_5 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3519239370576840341490235796169962485593606693169422741521959496357176834431436350186135599003986945379637311177526609158417484349574203144261829573309160012371361210472610520654219597385802187711452507537445736607723678593352056138254144540029184 (-2026672215754087098177/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_6 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3514073508723485876352662689832744538028789124498029038668639925014486936424181370555711186011631569106304509564929441868897212009214047100214383473868314069429945630867630422199213295684767337027552483692759542822105363312618055422590032354615552 (-505924312675144498191/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_7 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3425400689979167209918198667471660828279843823772933747548215736364832350979079086939021095101371739914025855925488666359245605611939101782683452594021978759523367724858998630437294942660788906212658311293680778525075997461707512549532124621779072 (-986316035507112297/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_8 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3387266810329223356713691765535340127437588714440472952608921400403376433439930061319163894819405049628879482684550680364218959651811932758347435514846787553312413483151702281205211408263872934298900122873045116627284884108239018780160782862962816 (-1950671412201524847/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_9 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 2897242999097306131218070201108084908992114757619245920459911927204843862545917388394806776712601921598661617259089024114610608845878472678966055061396632850285604006031017680638339780281600721325759611093032554538619026638299148349124710385389698 (-6673898848818423/2000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_10 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3161366098274648615134505751668716921615729195972633865086508649564627236012381450961608758307456513712853743622259529128915199477289786150688568321407263253857396298736356992606245896987542052682675138919511171813849519331275867893917968342098048 (-364115772520772643/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_11 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3441418380664993504416574253585209756043402833156830087994384128109190489121555429151207724264779282306836079685567460767559877067355617014633946914347954771872588388583322662456466722186436611589315285812342807956126800919204663035631473168392326 (-247732048427825457/62500000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_12 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3480186164483893983748619400752404011112139169019979064121692488452003402938259233213399032150319330960427800782238930190312639971064701834603433327944666968870336891448931491109020505471670287047671993622823971852882568809599774641256439221624966 (-2004182095815909009/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_13 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3268277577449571154812876681478406028481399542817609513866379806284318316529442274128133268115849664650955584025513737840585652079306312973378088551503791361568287181628915435269853849024154799477008520813679686723775062871474596740136675285819522 (-941073709150515237/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_0_14 : ReplayLeaf 61 15 := (decodeReplayLeaf 16 3369377335060679520565804454952712499014178986389511571097394023642553376482822639390704281972694664010385333291772838391417023091717478599910152012767788061605589214668683705741650029881504883373704505704434938137328060787969093182448585339039874 (-970184558625588669/250000000000000000:ℚ) true)

private def tree_adv320B1Span3p75_0 : ChartTree 61 15 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 0 true
              (.split 1 true
                (.split 2 true
                  (.split 1 false
                    (.split 2 false
                      (.split 1 true
                        (.split 2 true
                          (.split 2 false
                            (.split 1 false
                              (.leaf leaf_adv320B1Span3p75_0_0)
                              (.leaf leaf_adv320B1Span3p75_0_1))
                            (.leaf leaf_adv320B1Span3p75_0_2))
                          (.leaf leaf_adv320B1Span3p75_0_3))
                        (.leaf leaf_adv320B1Span3p75_0_4))
                      (.leaf leaf_adv320B1Span3p75_0_5))
                    (.leaf leaf_adv320B1Span3p75_0_6))
                  (.leaf leaf_adv320B1Span3p75_0_7))
                (.leaf leaf_adv320B1Span3p75_0_8))
              (.leaf leaf_adv320B1Span3p75_0_9))
            (.leaf leaf_adv320B1Span3p75_0_10))
          (.leaf leaf_adv320B1Span3p75_0_11))
        (.leaf leaf_adv320B1Span3p75_0_12))
      (.leaf leaf_adv320B1Span3p75_0_13))
    (.leaf leaf_adv320B1Span3p75_0_14)

private theorem support_adv320B1Span3p75_0 : ∀ j, ((model_adv320B1Span3p75_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p75_0_0_valid : leaf_adv320B1Span3p75_0_0.Valid model_adv320B1Span3p75_0 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv320B1Span3p75_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_1_valid : leaf_adv320B1Span3p75_0_1.Valid model_adv320B1Span3p75_0 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p75_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_2_valid : leaf_adv320B1Span3p75_0_2.Valid model_adv320B1Span3p75_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p75_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_3_valid : leaf_adv320B1Span3p75_0_3.Valid model_adv320B1Span3p75_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span3p75_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_4_valid : leaf_adv320B1Span3p75_0_4.Valid model_adv320B1Span3p75_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span3p75_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_5_valid : leaf_adv320B1Span3p75_0_5.Valid model_adv320B1Span3p75_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span3p75_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_6_valid : leaf_adv320B1Span3p75_0_6.Valid model_adv320B1Span3p75_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span3p75_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_7_valid : leaf_adv320B1Span3p75_0_7.Valid model_adv320B1Span3p75_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span3p75_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_8_valid : leaf_adv320B1Span3p75_0_8.Valid model_adv320B1Span3p75_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p75_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_9_valid : leaf_adv320B1Span3p75_0_9.Valid model_adv320B1Span3p75_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p75_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_10_valid : leaf_adv320B1Span3p75_0_10.Valid model_adv320B1Span3p75_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p75_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_11_valid : leaf_adv320B1Span3p75_0_11.Valid model_adv320B1Span3p75_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p75_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_12_valid : leaf_adv320B1Span3p75_0_12.Valid model_adv320B1Span3p75_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p75_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_13_valid : leaf_adv320B1Span3p75_0_13.Valid model_adv320B1Span3p75_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p75_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_0_14_valid : leaf_adv320B1Span3p75_0_14.Valid model_adv320B1Span3p75_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B1Span3p75_0_14 (by decide +kernel)

private theorem valid_adv320B1Span3p75_0 : tree_adv320B1Span3p75_0.Valid model_adv320B1Span3p75_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p75_0_0_valid,leaf_adv320B1Span3p75_0_1_valid⟩,leaf_adv320B1Span3p75_0_2_valid⟩,leaf_adv320B1Span3p75_0_3_valid⟩,leaf_adv320B1Span3p75_0_4_valid⟩,leaf_adv320B1Span3p75_0_5_valid⟩,leaf_adv320B1Span3p75_0_6_valid⟩,leaf_adv320B1Span3p75_0_7_valid⟩,leaf_adv320B1Span3p75_0_8_valid⟩,leaf_adv320B1Span3p75_0_9_valid⟩,leaf_adv320B1Span3p75_0_10_valid⟩,leaf_adv320B1Span3p75_0_11_valid⟩,leaf_adv320B1Span3p75_0_12_valid⟩,leaf_adv320B1Span3p75_0_13_valid⟩,leaf_adv320B1Span3p75_0_14_valid⟩

theorem middlePrimal_replay_adv320B1Span3p75_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p75_0.orders model_adv320B1Span3p75_0.signs := by
    simpa only [model_adv320B1Span3p75_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p75_0.orders model_adv320B1Span3p75_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p75_0.orders model_adv320B1Span3p75_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p75_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p75_0_0_valid
    · exact cap_adv320B1Span3p75_0_1_valid
    · exact cap_adv320B1Span3p75_0_2_valid
    · exact cap_adv320B1Span3p75_0_3_valid
    · exact cap_adv320B1Span3p75_0_4_valid
    · exact cap_adv320B1Span3p75_0_5_valid
    · exact cap_adv320B1Span3p75_0_6_valid
    · exact cap_adv320B1Span3p75_0_7_valid
    · exact cap_adv320B1Span3p75_0_8_valid
    · exact cap_adv320B1Span3p75_0_9_valid
    · exact cap_adv320B1Span3p75_0_10_valid
    · exact cap_adv320B1Span3p75_0_11_valid
    · exact cap_adv320B1Span3p75_0_12_valid
    · exact cap_adv320B1Span3p75_0_13_valid
    · exact cap_adv320B1Span3p75_0_14_valid
  have hExtra : model_adv320B1Span3p75_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p75_0.extra.bound := by
    simp only [model_adv320B1Span3p75_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p75_0.signs i (model_adv320B1Span3p75_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p75_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p75_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p75_0 valid_adv320B1Span3p75_0
private def cap_adv320B1Span3p75_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(30047/50000000:ℚ),(30047/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_1_valid : cap_adv320B1Span3p75_1_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(610351563/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(30047/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_2_valid : cap_adv320B1Span3p75_1_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997179266343/10000000000000:ℚ),(511411/100000000:ℚ),(60089/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_3_valid : cap_adv320B1Span3p75_1_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_3) (p:=(13/4:ℚ)) (caps:=![⟨(610351563/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(999717926783/1000000000000:ℚ),(8929/3125000:ℚ),(511411/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_4_valid : cap_adv320B1Span3p75_1_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_5_valid : cap_adv320B1Span3p75_1_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_6_valid : cap_adv320B1Span3p75_1_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_6) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_11_valid : cap_adv320B1Span3p75_1_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_11) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_12_valid : cap_adv320B1Span3p75_1_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_16 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_16_valid : cap_adv320B1Span3p75_1_16.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_16) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_19 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_19_valid : cap_adv320B1Span3p75_1_19.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_19) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_24 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_24_valid : cap_adv320B1Span3p75_1_24.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_24) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_25 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(14375117/50000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_25_valid : cap_adv320B1Span3p75_1_25.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_25) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_26 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(2500907/5000000:ℚ),(35111969/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_26_valid : cap_adv320B1Span3p75_1_26.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_26) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_27 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(39384187/100000000:ℚ),(14375117/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_27_valid : cap_adv320B1Span3p75_1_27.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_27) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p75_1_28 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(35111969/100000000:ℚ),(2500907/5000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p75_1_28_valid : cap_adv320B1Span3p75_1_28.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p75_1_28) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p75_1 : ChartReplay 128 187 29 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 66863085912154913344396287501216580619884795478188618159538175239237422672096653523887928756764738444231961477626161081234703455062469438064394547557736979977243303999874022474603366316757621652687478275642894581883640350527265278309248394166431636146890802839892332080208532027484252098116241606661579450517261906031046946722196392200568782354894449522788273569785635600975028090422961179073460758470817747996232626748237515621121594902821719323390470515772147580936083846757347763411920734164258501034927228853611625261110672308872314006272287278902151374975841420409693171873782160500583182125147461304093922489646816489066136084630087162775995512632643363549678819149143753558984230851874643760938011167584355714084891681937164752025233236727213368787775692867601204107394181254302444259399863501501296862195695105236850106379178014483969801744001785517525328671966677697638460319190123304062390230444220049596752820423863522163566847941705409437047868551395907398972157360473704479710248276561524998472415283274528569673931354541176872240133482744255736085783822341306445512835078301077185459445032545665069644297260459119325739872851493792137677113945400982455378148330625966262990356314645123708757448335045960095260587163459181452379337416084331520692207974695984708660022450074116147853077384663059318319987862728565032727202491436961840472057661245835072626671712490599175936635324251268453276116281537577751863738103737908834529415379209276236871585131949198844470153665875882435749309442522165686622105940734233253783338872083317787073188761772016035863594650209194844320878915387932904205782879631072939210664659171079207149501422750451232644001635834556545184309594716344012897586587895107160643181140317822974443317832715247830587430095376115260257535263758774653192996262913677427659503521896711521219424908133859413263515867576248343378528395515745005887489085615353681909937852700578262700696216183881410632926641837543138717803197878243264096769899609187102640404081928404642888601596349943498024999102870729567425837243055040312129982028646895698105338719341041078745124913824347084364381963650421115304154096236218976532789499691189997369117865967605011934122550692737614141631519722551689739199106758341601597856906271344503350037772607453747226110410175272748553460874404010815461111815990577718873651701632914793823472804976296453536209414717271225557512898116806278884960529999624895359078087354928160566742117480444284681793707943413761182059646683393516355149362029773385544664665635911350918193888363238741973416921737262632898727581972675273743509435060028967159490077632564249050325010109093267394615746186021838145809720861078780745923646913246289438129552746318323043631648313204739756795489535442804064154156897179051520050472185816802897455268637899583715717627983847487144554219941991434363266690973775566801422060643547420621436784233845794640373854084013318098501833897865981915062914847404236974259165410397269981573798797718071743190105192930845485474212039779367939334330911429747558596909420960066686165875814461483406441676157417365660298962878082504953850603167350782059845984538272135907852539080728966734812461201071816767693141506778307466835371360101087703402925182731365422199601900274493915782170476931142891151933794075855727330649118274690037482371655043466468910506667427884418326434409901161592935735445384330094839921359044985373765448798743794980377540440932801466031759494365919793518547848388500467647386372666168956933430237152008200753420656943540865818305119348634156757748893263107147555483730577758903359076579518645930351206783180873589555706342883783933971525201660218993352994853528502621883483375271884557801787156358483380723511003390995632598711110718548751944887281834675620919509148447576925024197846003909515114648952547894745284028668469046902502505921887280616932215410082224647171440537295977175606357964114734699441949536133698154356033161804706578053947254961388979500763676518385276617506697476780618113905235961068492716542392954256596360907044003324791257305206562065597768135646677022979440470543380110564834724648937686982319571282511916327846605065595149762914123354322418112527179196369011817457874202448332968856856477530175915051799962708431579018652145863888275183045385610730190601388093593218931228586007689471873549097241666916750973318381693276531639605396609893073773906417204632378489710608509410703264878349642235573390180238495617831970538716428344808404432596324450622327308189133168202437022026150285530479176263482574309054521067722771314416584872060997039121574210142877370969108524841182597398094571570478109128813089105880764907265747935767922894025626049151230717842468462994125058075734121531616968954150858419613423868805308102220418619669461881139180271809973577400124245680534734724840509281770909642194087834808671066264494409006256182 j.val
  caps := ![cap_adv320B1Span3p75_0_1,cap_adv320B1Span3p75_1_1,cap_adv320B1Span3p75_1_2,cap_adv320B1Span3p75_1_3,cap_adv320B1Span3p75_1_4,cap_adv320B1Span3p75_1_5,cap_adv320B1Span3p75_1_6,cap_adv320B1Span3p75_0_5,cap_adv320B1Span3p75_0_2,cap_adv320B1Span3p75_0_3,cap_adv320B1Span3p75_0_4,cap_adv320B1Span3p75_1_11,cap_adv320B1Span3p75_1_12,cap_adv320B1Span3p75_0_6,cap_adv320B1Span3p75_0_8,cap_adv320B1Span3p75_0_0,cap_adv320B1Span3p75_1_16,cap_adv320B1Span3p75_0_7,cap_adv320B1Span3p75_0_9,cap_adv320B1Span3p75_1_19,cap_adv320B1Span3p75_0_11,cap_adv320B1Span3p75_0_12,cap_adv320B1Span3p75_0_14,cap_adv320B1Span3p75_0_10,cap_adv320B1Span3p75_1_24,cap_adv320B1Span3p75_1_25,cap_adv320B1Span3p75_1_26,cap_adv320B1Span3p75_1_27,cap_adv320B1Span3p75_1_28]
  extra := asRow 0 0

private def leaf_adv320B1Span3p75_1_0 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3547471952061104222164282990587461281698660038520402981133752718020029034126792338291597966818414942667404746623445940683154648005808463179419415089107265378039895535980353969912501944579359959371456184812572778910275615421427243847970805923414272 (-40858617480291849/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_1 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3547338513631652296846459048289020163089873736340784823205276844078636501479315337232589356690120266254549981042545187814234713408811490918104780052941714746315213428785341229167377895279165297358748775825594136711413198720283947328898555662713088 (-510713507106834198891/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_2 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3539161053478461075789089371997546981854261700070127946500789589186475819843544804163920965209061899280653116629148280185967007881788854292295410589445468960843732984889243162457539744444276609063185499834732368952504009438774067020005695392469248 (-63692024257238011761/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_3 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3539150686799772673260176785569581822220718138942644448108649949289845639476880632610185084746820346787275298132953031686862800075862936864059059084239564199614981488736683197917209203623176187296601771231694299915986845882055060913638527489396992 (-2038138796120289598713/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_4 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3514283941882092213522620871021232937779007592954365085682842400331603624686622068543264354210784722896209281652473587895427914199287500613406641062453384879298591637490001081823724785055892433951561930641764027640224437834089547965977853026394242 (-2023818501574527/500000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_5 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3516291691446604946820214799563714917573139931146153336885183469397315587909878669603501349620474529369219781981891579268437983858534778983231681015336955922141714033424030707190266756525247165442262481886649121948249030317522763718778154690936960 (-1012487336307313401/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_6 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3542171088962416220421552913886466565900051592956860240872492782122210110046572919951474229523960283980975862630288655430351146753109938835215700585441689776729390614090000800416453490331785980225117702814440973675896912163062275121491380970451074 (-127492388684980923/31250000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_7 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3544929094338353302949461929830018253826833039922173148410029534888805886220586868734367234437281842755701389889927594350628336359710906163019573923171956827172958167127775505105971335893757667144389357843663107082468278055504713435504128697794823 (-2041466479915900971/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_8 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3522620184128967320542539527753480890247148688364884318895965921876345745803035555284490918079131808973646314423196715423792633119941270009514397133950083405709871070257275658474595657772458344443779381760650576517252466962259402007938939606057223 (-5071547976193683693/1250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_9 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3523231609796144749190919451818528245814324374044541989733289604434520014274061507999957895946172956811475455708549588054633953783463843385526402343332627134740873673665869609822566806646981564965769951992184908582306274726964453401762027509964930 (-1014485641452301221/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_10 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3432019215242427579814795828868517809190702165499664119383974534564366017149021880296670811344063570750553889425743940183314295166523408693180628606978088930188264518081441123823455267351844155765272739599191722255197101061034839184493264731709570 (-1976443570559287359/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_11 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3514562149156145597200873423838963007967556279278704741001762564758118444907508637027577938216216219390654593167181998359628203809416708058124085596230615217268723334012269904152185957698765704902321685507491749645137466870950780421634177516347522 (-2023978656497413149/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_12 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3461836960876520851184624050251291045929307764454484818111040536221948599754616430724914459962739262741633281240660944948257230462351716467153400850107502130810485204125881774396120382465834674297946933173048309601868302949000900635545267167527180 (-31150235991453597/7812500000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_13 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3531819152836958153438146366774292937098551318150024461356265444915722570136297381801810676953399944104406594673586443028148452662707398377951036694736747688415033467857364756880342859016661720633258062040271924102005406629067489575802389011857676 (-508479182731482147/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_14 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3478775306398849925481974714363553402506616934720429449748095138895337743544097984716257522053144629598669790521869265435967978282869910857677551300783022456317874622236722428807256921102853252697917805139646889560704533391064945979014160557678720 (-2003369635953329397/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_15 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3488213854781659790301102710381489058889371069862645448751867308538727589273581443534478496230585247167006826670147615071762739182780353653584844646741697495548263411431776990332088628100087144150952404393144991872906321176338929043588464110698767 (-1004402557207932591/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_16 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3262018916590235026335511761787598647081272856485289948224752384101211885744376322817841533670427752863961855055851479016911815681105746733467016544589653681338949534383128526714651063394705656740859062452075071622774306793849625866459097727766658 (-375708633932027907/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_17 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3438835514855644978694528403571835878516973595598075951373106725691446721698169746038896739300022537572224419381939035295897358376687238274123912343101254969296248672691228523829186943722770311417384949845347958788152037392447020005429378814279955 (-154716322527879/39062500000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_18 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3479991724141154105044174807194334031566970617142020406774089341472305456386690118417168175596042856530003577484661771422448449449666115690111113040402314998193819678461636332753141717425885675954039145428678978676421036316400630239434600851144979 (-2004070114693611/500000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_19 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3507622881979890897880562040703240815366752504340725604886564646359791142148965085225848045627945735355866741613872351125004802529655575969008384749359420497768859268182050911728342459278697541293326786220906307689167769611012446318331871979864335 (-403996492689439017/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_20 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3299679263027718826704897821546299820847458824683030829608760403553010611262288618938985773563309596200125210605997953831515471560799547232977424769183190814724901573390245069355602431812342368522034821172586715213257998319621555477640902998302850 (-1900231174935638097/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_21 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3445618396255904255283975241102555541429838955568927507601406348327599314829903518851231306861298562114864432033193953961789061919800407918559100695530064739139828286385755848932948945144637668574810707498360733059126209881601974620205999542808704 (-1984275104726807223/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_22 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3402402057026879632349243916164237837437258488729387501541905463643642756967545098960652097103368184013514691094440355292130953876411154023059426252725312504686581769441859719924345124651336884781041647624123231049380782394119635345684317566959744 (-391877499089409489/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_23 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3529524079572409528404992137212670603646456800452832861854991423403755884608015470644123808864791169218331654480044603936267415715913137588191211299659542319054950432136243534118062320959696565011848125066119160739727505751377844231830812087255311 (-508148762233162797/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_24 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3382673824684606338231451317469184233552963922100980139185519161011870934841256337965986663472160245973954787579104273859974669639324551901510325238615134545452523155091390906681065729567355719786874985749190510937726976860860846107356683986440321 (-194802637875022587/50000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_25 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3501738619712187487893772634495673416444247432181437788838886753814415326851771726629965002051196457048929771431263493105892459725216259303428359556416996269296711110238374554885004776078936232497504930334455751506831364916590971188477758974165263 (-1008296915230967732583/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_26 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3547487267656754640235591934949543692049903993114299601369422912014129797599471800933934934241325767377993499375641206410838413993708816759192482953800121757787844877765618341000040231009246339200426573909027188151186002578013876802233695622889743 (-408587942620371002499/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_27 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3504343208662305997422804844265684309678918128214835971936274656262725064361070562775875973690738201995480054130828840884977797573475478960658032410672479406290696808413915754022354292825096333638813118822492738690969515732439155179266805030928513 (-504523439739640429203/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_28 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3534360369603032310314438549473427210260928816289102166315904474368963591474912163413488879435827493907531295302252797929693578130576369541280812805883967416734622272286513154514338089349594269213429825444144359698817115257823875747669720540897408 (-50884503957749004963/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_29 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 2881296494674937077679287127855055955926764210181583669795546192973490308962308137514825042419654559180782046203034779969178935459925926203568762773463303319330033689713347539374614795043761154240507525184202017781036428485870642389451283170656536 (-254605971043298098281/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_30 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 2932633668028335619147541128515401603792410626806020798784225669938771547827124359894581402275982711482110447608872727889433428572110681627732385730942219500226682403012279399231624433845716094960802962071576219059276305092156677246249106778849560 (-395169731135605479/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_31 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 2606803226520172102821881117492566009077148492928501245114737077570919672890590922775332737224154259498600354452845096973062062617015603466498323607668208440154721854350748251853414329186447351963711910665136814318940221565893833309039921178312984 (-1272699030449727/312500000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_32 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3019526048778282128251499051884659970042087794101138392324852660211374589883729649378387417301479334628712915174910638850902828367014702946402703317446028056969379401795908647243477498251874954497486390754001398282502070734532241906776399968022808 (-404937000422429718453/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_33 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 2565396159238556753092158376050841154239731126759550886298956495544159503040663889784826796160588229565635893282910623778441547193640838355752017086972242557248280969891182405178411534743482337698854505693666113487087810922239439412792279253090587 (-1012829789796331626027/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_34 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 1384089237634473086626477287852810823143353935749624695328199774223477306513513655201341390406009446313527065249510051130619447371022956070907696445157915593503254485099198713992218740021866241357930894300034913831745007216976455477875640319050012 (-20179851175061493/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_35 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 3196199545202699751383565245015193817637794934155438801195444128134476447303300978398376883670573658864790492496312013604953183406512516464322915506423770268804717667858615421428894170295869353405970872760087518273390121062737393787946593769718040 (-394829030936370363/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_36 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 2298147376201939567608978520877182221384205132018273519230859567828155555159400247956337846414487294637173049428116284700115784863074538690774441937332154158431938302808409371141585783481710432676543224751899374952289721667575965708683199432065304 (-39076370680556127/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p75_1_37 : ReplayLeaf 187 29 := (decodeReplayLeaf 16 2538467226669783495022600454214532473757377581875996030507274727952656207135477607644124740085960608092004018740015728387064801955977897652757926548428579283752794105703231294256317999191162432310423247516803705725269386194151233159999033234915608 (-408400748985136607451/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p75_1 : ChartTree 187 29 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.split 1 true
                      (.split 1 false
                        (.split 0 true
                          (.split 2 true
                            (.split 1 true
                              (.split 2 false
                                (.split 1 false
                                  (.split 0 false
                                    (.split 0 true
                                      (.split 2 true
                                        (.split 1 true
                                          (.split 1 false
                                            (.leaf leaf_adv320B1Span3p75_1_0)
                                            (.leaf leaf_adv320B1Span3p75_1_1))
                                          (.leaf leaf_adv320B1Span3p75_1_2))
                                        (.leaf leaf_adv320B1Span3p75_1_3))
                                      (.leaf leaf_adv320B1Span3p75_1_4))
                                    (.leaf leaf_adv320B1Span3p75_1_5))
                                  (.leaf leaf_adv320B1Span3p75_1_6))
                                (.leaf leaf_adv320B1Span3p75_1_7))
                              (.leaf leaf_adv320B1Span3p75_1_8))
                            (.leaf leaf_adv320B1Span3p75_1_9))
                          (.leaf leaf_adv320B1Span3p75_1_10))
                        (.leaf leaf_adv320B1Span3p75_1_11))
                      (.leaf leaf_adv320B1Span3p75_1_12))
                    (.leaf leaf_adv320B1Span3p75_1_13))
                  (.leaf leaf_adv320B1Span3p75_1_14))
                (.leaf leaf_adv320B1Span3p75_1_15))
              (.leaf leaf_adv320B1Span3p75_1_16))
            (.leaf leaf_adv320B1Span3p75_1_17))
          (.leaf leaf_adv320B1Span3p75_1_18))
        (.split 0 true
          (.leaf leaf_adv320B1Span3p75_1_19)
          (.leaf leaf_adv320B1Span3p75_1_20)))
      (.split 2 true
        (.leaf leaf_adv320B1Span3p75_1_21)
        (.leaf leaf_adv320B1Span3p75_1_22)))
    (.split 0 false
      (.split 2 true
        (.split 0 true
          (.leaf leaf_adv320B1Span3p75_1_23)
          (.leaf leaf_adv320B1Span3p75_1_24))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv320B1Span3p75_1_25)
            (.leaf leaf_adv320B1Span3p75_1_26))
          (.leaf leaf_adv320B1Span3p75_1_27)))
      (.split 0 true
        (.leaf leaf_adv320B1Span3p75_1_28)
        (.split 2 true
          (.leaf leaf_adv320B1Span3p75_1_29)
          (.split 1 true
            (.split 1 false
              (.split 2 false
                (.leaf leaf_adv320B1Span3p75_1_30)
                (.leaf leaf_adv320B1Span3p75_1_31))
              (.split 2 false
                (.leaf leaf_adv320B1Span3p75_1_32)
                (.split 0 true
                  (.leaf leaf_adv320B1Span3p75_1_33)
                  (.leaf leaf_adv320B1Span3p75_1_34))))
            (.split 2 false
              (.leaf leaf_adv320B1Span3p75_1_35)
              (.split 1 false
                (.leaf leaf_adv320B1Span3p75_1_36)
                (.leaf leaf_adv320B1Span3p75_1_37)))))))

private def supportIndex_adv320B1Span3p75_1 {n : ℕ} (start : ℕ) (h : start+n≤187)
    (j : Fin n) : Fin 187 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B1Span3p75_1_through64 : ∀ j : Fin 64, ((model_adv320B1Span3p75_1.support (supportIndex_adv320B1Span3p75_1 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span3p75_1_through128 : ∀ j : Fin 64, ((model_adv320B1Span3p75_1.support (supportIndex_adv320B1Span3p75_1 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span3p75_1_through187 : ∀ j : Fin 59, ((model_adv320B1Span3p75_1.support (supportIndex_adv320B1Span3p75_1 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_adv320B1Span3p75_1 : ∀ j, ((model_adv320B1Span3p75_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B1Span3p75_1 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B1Span3p75_1_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B1Span3p75_1 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B1Span3p75_1_through128 a
    rwa [hEq] at hValid
  by_cases ht187 : j.val<187
  · let a : Fin 59 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B1Span3p75_1 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B1Span3p75_1_through187 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B1Span3p75_1_0_valid : leaf_adv320B1Span3p75_1_0.Valid model_adv320B1Span3p75_1 ((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span3p75_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_1_valid : leaf_adv320B1Span3p75_1_1.Valid model_adv320B1Span3p75_1 ((((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p75_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_2_valid : leaf_adv320B1Span3p75_1_2.Valid model_adv320B1Span3p75_1 (((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p75_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_3_valid : leaf_adv320B1Span3p75_1_3.Valid model_adv320B1Span3p75_1 ((((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span3p75_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_4_valid : leaf_adv320B1Span3p75_1_4.Valid model_adv320B1Span3p75_1 (((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p75_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_5_valid : leaf_adv320B1Span3p75_1_5.Valid model_adv320B1Span3p75_1 ((((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p75_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_6_valid : leaf_adv320B1Span3p75_1_6.Valid model_adv320B1Span3p75_1 (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p75_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_7_valid : leaf_adv320B1Span3p75_1_7.Valid model_adv320B1Span3p75_1 ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p75_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_8_valid : leaf_adv320B1Span3p75_1_8.Valid model_adv320B1Span3p75_1 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span3p75_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_9_valid : leaf_adv320B1Span3p75_1_9.Valid model_adv320B1Span3p75_1 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span3p75_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_10_valid : leaf_adv320B1Span3p75_1_10.Valid model_adv320B1Span3p75_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p75_1_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_11_valid : leaf_adv320B1Span3p75_1_11.Valid model_adv320B1Span3p75_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p75_1_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_12_valid : leaf_adv320B1Span3p75_1_12.Valid model_adv320B1Span3p75_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span3p75_1_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_13_valid : leaf_adv320B1Span3p75_1_13.Valid model_adv320B1Span3p75_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B1Span3p75_1_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_14_valid : leaf_adv320B1Span3p75_1_14.Valid model_adv320B1Span3p75_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span3p75_1_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_15_valid : leaf_adv320B1Span3p75_1_15.Valid model_adv320B1Span3p75_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span3p75_1_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_16_valid : leaf_adv320B1Span3p75_1_16.Valid model_adv320B1Span3p75_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p75_1_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_17_valid : leaf_adv320B1Span3p75_1_17.Valid model_adv320B1Span3p75_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span3p75_1_17 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_18_valid : leaf_adv320B1Span3p75_1_18.Valid model_adv320B1Span3p75_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span3p75_1_18 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_19_valid : leaf_adv320B1Span3p75_1_19.Valid model_adv320B1Span3p75_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_adv320B1Span3p75_1_19 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_20_valid : leaf_adv320B1Span3p75_1_20.Valid model_adv320B1Span3p75_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p75_1_20 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_21_valid : leaf_adv320B1Span3p75_1_21.Valid model_adv320B1Span3p75_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_adv320B1Span3p75_1_21 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_22_valid : leaf_adv320B1Span3p75_1_22.Valid model_adv320B1Span3p75_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_adv320B1Span3p75_1_22 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_23_valid : leaf_adv320B1Span3p75_1_23.Valid model_adv320B1Span3p75_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) leaf_adv320B1Span3p75_1_23 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_24_valid : leaf_adv320B1Span3p75_1_24.Valid model_adv320B1Span3p75_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p75_1_24 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_25_valid : leaf_adv320B1Span3p75_1_25.Valid model_adv320B1Span3p75_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_adv320B1Span3p75_1_25 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_26_valid : leaf_adv320B1Span3p75_1_26.Valid model_adv320B1Span3p75_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p75_1_26 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_27_valid : leaf_adv320B1Span3p75_1_27.Valid model_adv320B1Span3p75_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv320B1Span3p75_1_27 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_28_valid : leaf_adv320B1Span3p75_1_28.Valid model_adv320B1Span3p75_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p75_1_28 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_29_valid : leaf_adv320B1Span3p75_1_29.Valid model_adv320B1Span3p75_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv320B1Span3p75_1_29 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_30_valid : leaf_adv320B1Span3p75_1_30.Valid model_adv320B1Span3p75_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_adv320B1Span3p75_1_30 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_31_valid : leaf_adv320B1Span3p75_1_31.Valid model_adv320B1Span3p75_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B1Span3p75_1_31 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_32_valid : leaf_adv320B1Span3p75_1_32.Valid model_adv320B1Span3p75_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B1Span3p75_1_32 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_33_valid : leaf_adv320B1Span3p75_1_33.Valid model_adv320B1Span3p75_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_adv320B1Span3p75_1_33 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_34_valid : leaf_adv320B1Span3p75_1_34.Valid model_adv320B1Span3p75_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_adv320B1Span3p75_1_34 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_35_valid : leaf_adv320B1Span3p75_1_35.Valid model_adv320B1Span3p75_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 2 false false) leaf_adv320B1Span3p75_1_35 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_36_valid : leaf_adv320B1Span3p75_1_36.Valid model_adv320B1Span3p75_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 2 false true).bisect 1 false false) leaf_adv320B1Span3p75_1_36 (by decide +kernel)
private theorem leaf_adv320B1Span3p75_1_37_valid : leaf_adv320B1Span3p75_1_37.Valid model_adv320B1Span3p75_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p75_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 2 false true).bisect 1 false true) leaf_adv320B1Span3p75_1_37 (by decide +kernel)

private theorem valid_adv320B1Span3p75_1 : tree_adv320B1Span3p75_1.Valid model_adv320B1Span3p75_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p75_1_0_valid,leaf_adv320B1Span3p75_1_1_valid⟩,leaf_adv320B1Span3p75_1_2_valid⟩,leaf_adv320B1Span3p75_1_3_valid⟩,leaf_adv320B1Span3p75_1_4_valid⟩,leaf_adv320B1Span3p75_1_5_valid⟩,leaf_adv320B1Span3p75_1_6_valid⟩,leaf_adv320B1Span3p75_1_7_valid⟩,leaf_adv320B1Span3p75_1_8_valid⟩,leaf_adv320B1Span3p75_1_9_valid⟩,leaf_adv320B1Span3p75_1_10_valid⟩,leaf_adv320B1Span3p75_1_11_valid⟩,leaf_adv320B1Span3p75_1_12_valid⟩,leaf_adv320B1Span3p75_1_13_valid⟩,leaf_adv320B1Span3p75_1_14_valid⟩,leaf_adv320B1Span3p75_1_15_valid⟩,leaf_adv320B1Span3p75_1_16_valid⟩,leaf_adv320B1Span3p75_1_17_valid⟩,leaf_adv320B1Span3p75_1_18_valid⟩,⟨leaf_adv320B1Span3p75_1_19_valid,leaf_adv320B1Span3p75_1_20_valid⟩⟩,⟨leaf_adv320B1Span3p75_1_21_valid,leaf_adv320B1Span3p75_1_22_valid⟩⟩,⟨⟨⟨leaf_adv320B1Span3p75_1_23_valid,leaf_adv320B1Span3p75_1_24_valid⟩,⟨⟨leaf_adv320B1Span3p75_1_25_valid,leaf_adv320B1Span3p75_1_26_valid⟩,leaf_adv320B1Span3p75_1_27_valid⟩⟩,⟨leaf_adv320B1Span3p75_1_28_valid,⟨leaf_adv320B1Span3p75_1_29_valid,⟨⟨⟨leaf_adv320B1Span3p75_1_30_valid,leaf_adv320B1Span3p75_1_31_valid⟩,⟨leaf_adv320B1Span3p75_1_32_valid,⟨leaf_adv320B1Span3p75_1_33_valid,leaf_adv320B1Span3p75_1_34_valid⟩⟩⟩,⟨leaf_adv320B1Span3p75_1_35_valid,⟨leaf_adv320B1Span3p75_1_36_valid,leaf_adv320B1Span3p75_1_37_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p75_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p75_1.orders model_adv320B1Span3p75_1.signs := by
    simpa only [model_adv320B1Span3p75_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p75_1.orders model_adv320B1Span3p75_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p75_1.orders model_adv320B1Span3p75_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p75_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p75_0_1_valid
    · exact cap_adv320B1Span3p75_1_1_valid
    · exact cap_adv320B1Span3p75_1_2_valid
    · exact cap_adv320B1Span3p75_1_3_valid
    · exact cap_adv320B1Span3p75_1_4_valid
    · exact cap_adv320B1Span3p75_1_5_valid
    · exact cap_adv320B1Span3p75_1_6_valid
    · exact cap_adv320B1Span3p75_0_5_valid
    · exact cap_adv320B1Span3p75_0_2_valid
    · exact cap_adv320B1Span3p75_0_3_valid
    · exact cap_adv320B1Span3p75_0_4_valid
    · exact cap_adv320B1Span3p75_1_11_valid
    · exact cap_adv320B1Span3p75_1_12_valid
    · exact cap_adv320B1Span3p75_0_6_valid
    · exact cap_adv320B1Span3p75_0_8_valid
    · exact cap_adv320B1Span3p75_0_0_valid
    · exact cap_adv320B1Span3p75_1_16_valid
    · exact cap_adv320B1Span3p75_0_7_valid
    · exact cap_adv320B1Span3p75_0_9_valid
    · exact cap_adv320B1Span3p75_1_19_valid
    · exact cap_adv320B1Span3p75_0_11_valid
    · exact cap_adv320B1Span3p75_0_12_valid
    · exact cap_adv320B1Span3p75_0_14_valid
    · exact cap_adv320B1Span3p75_0_10_valid
    · exact cap_adv320B1Span3p75_1_24_valid
    · exact cap_adv320B1Span3p75_1_25_valid
    · exact cap_adv320B1Span3p75_1_26_valid
    · exact cap_adv320B1Span3p75_1_27_valid
    · exact cap_adv320B1Span3p75_1_28_valid
  have hExtra : model_adv320B1Span3p75_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p75_1.extra.bound := by
    simp only [model_adv320B1Span3p75_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p75_1.signs i (model_adv320B1Span3p75_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p75_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p75_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p75_1 valid_adv320B1Span3p75_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,true,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p75_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p75_1 p ha hb X h

#print axioms solution
