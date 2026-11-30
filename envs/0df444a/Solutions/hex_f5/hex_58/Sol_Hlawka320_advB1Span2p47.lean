-- Prove2me | solution 1 for Hlawka320.advB1Span2p47
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:56:48.172235+00:00
-- url     : https://prove2.me/submissions/5368d100-d983-4626-a596-847336c485b0

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225701506607, 10225701506610), (10452934532226, 10452934532229), (10681686027537, 10681686027540),
  (10911943248178, 10911943248181), (11143693743223, 11143693743226), (11376925344253, 11376925344256), (11611626154994, 11611626154997),
  (11847784541467, 11847784541470), (12085389122630, 12085389122633), (12324428761483, 12324428761486), (12564892556591, 12564892556594),
  (12806769834023, 12806769834026), (13050050139661, 13050050139664), (13294723231870, 13294723231873), (13540779074502, 13540779074505),
  (13788207830218, 13788207830221), (14036999854103, 14036999854106), (14287145687573, 14287145687576), (14538636052532, 14538636052535),
  (14791461845797, 14791461845800), (15045614133744, 15045614133747), (15301084147195, 15301084147198), (15557863276501, 15557863276504),
  (15815943066841, 15815943066844), (16075315213700, 16075315213703), (16335971558540, 16335971558543), (16597904084630, 16597904084633),
  (16861104913051, 16861104913054), (17125566298847, 17125566298850), (17391280627332, 17391280627335), (17658240410529, 17658240410532),
  (17926438283750, 17926438283753), (18195867002297, 18195867002300), (18466519438290, 18466519438293), (18738388577606, 18738388577609),
  (19011467516930, 19011467516933), (19285749460913, 19285749460916), (19561227719428, 19561227719431), (19837895704921, 19837895704924),
  (20115746929860, 20115746929863), (20394775004261, 20394775004264), (20674973633309, 20674973633312), (20956336615054, 20956336615057),
  (21238857838180, 21238857838183), (21522531279856, 21522531279859), (21807351003652, 21807351003655), (22093311157522, 22093311157525),
  (22380405971857, 22380405971860), (22668629757593, 22668629757596), (22957976904383, 22957976904386), (23248441878828, 23248441878831),
  (23540019222758, 23540019222761), (23832703551568, 23832703551571), (24126489552607, 24126489552610), (24421371983613, 24421371983616),
  (24717345671194, 24717345671197), (25014405509358, 25014405509361), (25312546458081, 25312546458084), (25611763541925, 25611763541928),
  (25912051848687, 25912051848690), (26213406528089, 26213406528092), (26515822790515, 26515822790518), (26819295905769, 26819295905772),
  (27123821201876, 27123821201879)
]

def supportGridAdverse375BLower320B1Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B1Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span2N64 : supportGridAdverse375BLower320B1Span2N64.Valid (131/91:ℚ) (131/91:ℚ) := by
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
private def cap_adv320B1Span2p47_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_0_valid : cap_adv320B1Span2p47_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p47_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_1_valid : cap_adv320B1Span2p47_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p47_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_2_valid : cap_adv320B1Span2p47_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p47_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_3_valid : cap_adv320B1Span2p47_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p47_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_4_valid : cap_adv320B1Span2p47_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p47_0_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_5_valid : cap_adv320B1Span2p47_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p47_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_6_valid : cap_adv320B1Span2p47_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p47_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_7_valid : cap_adv320B1Span2p47_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p47_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_8_valid : cap_adv320B1Span2p47_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p47_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_9_valid : cap_adv320B1Span2p47_0_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p47_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_10_valid : cap_adv320B1Span2p47_0_10.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_10) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p47_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_11_valid : cap_adv320B1Span2p47_0_11.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_11) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span2p47_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span2p47_0_12_valid : cap_adv320B1Span2p47_0_12.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span2p47_0_12) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span2p47_0 : ChartReplay 64 48 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span2N64 (by decide) (131/91:ℚ) 1824623257269520378917472961530869522725933385483320790285404615516889131511534088512777172161915481084578267446331963561027468537535295835565976919706811092076341558718112348848954940898271902086241820055624248744243134098288490649052200830932470378227398835234165226320760504508270675759387915298262259382827233200340008626518785046485296025884792448287102647660433185863619281393497136503919552298299335757500130430653714574807603010823142161255860041239731852761879161131608672277240218961135471522612194997301995158609868850614649100413287533558437429526630351303168340063710466917586982009337636593589548071068215608666632492834120386448236396417858397337163715466023672794242321955977923904765550492395796896868936703060181209392567273760428442638078749291928793090777347001880252175146278592241541262893274714515713306981536435051417274983344688361671691831137638393836937301304121874660633919379903629291116237899354712813447129960963492387255004258425478186725920229462347562644897131870479151836642880596164300287634897918848567312876505417473809287878079439136754816597210732415828468032790260778642573775770798880534149448762764316425073979773266384195609599928145459851799314632302677861051434460643757961018566153569620089510363 j.val
  caps := ![cap_adv320B1Span2p47_0_0,cap_adv320B1Span2p47_0_1,cap_adv320B1Span2p47_0_2,cap_adv320B1Span2p47_0_3,cap_adv320B1Span2p47_0_4,cap_adv320B1Span2p47_0_5,cap_adv320B1Span2p47_0_6,cap_adv320B1Span2p47_0_7,cap_adv320B1Span2p47_0_8,cap_adv320B1Span2p47_0_9,cap_adv320B1Span2p47_0_10,cap_adv320B1Span2p47_0_11,cap_adv320B1Span2p47_0_12]
  extra := asRow 0 0

private def leaf_adv320B1Span2p47_0_0 : ReplayLeaf 48 13 := (decodeReplayLeaf 16 3547396233631586937786240611768608234120651025271812227033226197624399481007542914936009496495396803837981081033646437282341364431125277304625276005586282297307889368791235329707967397864172798666323071051402940012610788060693016543683220418560256 (-2042887297942663971/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p47_0_1 : ReplayLeaf 48 13 := (decodeReplayLeaf 16 3443375156384798340518485527121859589075829232392247279980254839912282540051416957271144407993679908989642945207304893754929761279120121433238977241876934082663511209814085972420728111355634150659622681856599918613242549708003155251327537329127554 (-1982983254881192763/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p47_0_2 : ReplayLeaf 48 13 := (decodeReplayLeaf 16 3435027661863568845535611324380800534074139851051526427446363884877695992211390125975830837276966606675123319264837684119859084075966277253193415308847670556385408155248244649345408259473659033422698155998838798062974717067191185920023210173157506 (-1978176073793577771/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p47_0_3 : ReplayLeaf 48 13 := (decodeReplayLeaf 16 3485151621247222323691032838410044774590235206647524412242316598726240523226566245154206144995343688742994520376538727204058909791611334825456511756735001848592138650868492194329370653082875343613836126948054279004758620414943056822866011975024899 (-501760407158570511/125000000000000000:ℚ) true)
private def leaf_adv320B1Span2p47_0_4 : ReplayLeaf 48 13 := (decodeReplayLeaf 16 3519500412923114438207405074936781646935933797843281975825041127727551224937362012785550262485145664829877195024654526285230692269829213550291828434275081130466520950442833957633544558208615594469780588675430099176320392731499789917100856865685763 (-2026822527856598823/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p47_0_5 : ReplayLeaf 48 13 := (decodeReplayLeaf 16 3305978036161377114351706939151690498762136063838047194721282128039309509726606419106566526556015034632322372952353598946322686619647319815954538257672941153803142596473027851541109151493341273146113654817529094217739944062843157922875222955585666 (-951929237661708681/250000000000000000:ℚ) true)
private def leaf_adv320B1Span2p47_0_6 : ReplayLeaf 48 13 := (decodeReplayLeaf 16 3460323009037080502100658492028077868787707641309629927786756223342981681823123882709656822927867054001400263424567802262855104070141715460871468741454537937405711853374386533154049554122326471823159253238112730881162435091240396919395885807112455 (-996371613162644188059/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span2p47_0_7 : ReplayLeaf 48 13 := (decodeReplayLeaf 16 3403205995563875297654276573710609536353413781896691145855713463916082435934983753894248382534203920539682842711771445319257257422582011277259218651948812883066691731102659406479641138497154475424880250119334385065366420135194746492831047946043655 (-1959850493365829553/500000000000000000:ℚ) true)
private def leaf_adv320B1Span2p47_0_8 : ReplayLeaf 48 13 := (decodeReplayLeaf 16 3441305467217468456452071573112913043240075789394852621513732726637344077406823990360397828967096144866772054242237921484243768407619349695230795074309954073112977196408098216756030550396755866050293210013792293857039367205335758562721356758376578 (-39635826605332551/10000000000000000:ℚ) true)
private def leaf_adv320B1Span2p47_0_9 : ReplayLeaf 48 13 := (decodeReplayLeaf 16 3479066432950866587950787212606609888667974008176041831883021881011295642752641023669391674097581922981461594359527542586437093949792046993468723383773298158645000702525172871273434343046966198904519922228967223912414896012171824962003841648795776 (-400707452778531303/100000000000000000:ℚ) true)
private def leaf_adv320B1Span2p47_0_10 : ReplayLeaf 48 13 := (decodeReplayLeaf 16 3544071551216580489914604021673357809402882493052952625743812785879218170786759030090572916255446016076086132616867964082674597040485672520219481155085680178104201744082493777867273879759948142382908446541803452627654033143539113420792844297576582 (-2040972631308460179/500000000000000000:ℚ) true)

private def tree_adv320B1Span2p47_0 : ChartTree 48 13 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.split 2 true
                  (.split 1 true
                    (.split 0 true
                      (.leaf leaf_adv320B1Span2p47_0_0)
                      (.leaf leaf_adv320B1Span2p47_0_1))
                    (.leaf leaf_adv320B1Span2p47_0_2))
                  (.leaf leaf_adv320B1Span2p47_0_3))
                (.leaf leaf_adv320B1Span2p47_0_4))
              (.leaf leaf_adv320B1Span2p47_0_5))
            (.leaf leaf_adv320B1Span2p47_0_6))
          (.leaf leaf_adv320B1Span2p47_0_7))
        (.leaf leaf_adv320B1Span2p47_0_8))
      (.leaf leaf_adv320B1Span2p47_0_9))
    (.leaf leaf_adv320B1Span2p47_0_10)

private theorem support_adv320B1Span2p47_0 : ∀ j, ((model_adv320B1Span2p47_0.support j).witness).Valid supportGridAdverse375BLower320B1Span2N64 (131/91:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span2p47_0_0_valid : leaf_adv320B1Span2p47_0_0.Valid model_adv320B1Span2p47_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p47_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span2p47_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span2p47_0_1_valid : leaf_adv320B1Span2p47_0_1.Valid model_adv320B1Span2p47_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p47_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span2p47_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span2p47_0_2_valid : leaf_adv320B1Span2p47_0_2.Valid model_adv320B1Span2p47_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p47_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B1Span2p47_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span2p47_0_3_valid : leaf_adv320B1Span2p47_0_3.Valid model_adv320B1Span2p47_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p47_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span2p47_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span2p47_0_4_valid : leaf_adv320B1Span2p47_0_4.Valid model_adv320B1Span2p47_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p47_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv320B1Span2p47_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span2p47_0_5_valid : leaf_adv320B1Span2p47_0_5.Valid model_adv320B1Span2p47_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p47_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span2p47_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span2p47_0_6_valid : leaf_adv320B1Span2p47_0_6.Valid model_adv320B1Span2p47_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p47_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span2p47_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span2p47_0_7_valid : leaf_adv320B1Span2p47_0_7.Valid model_adv320B1Span2p47_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p47_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span2p47_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span2p47_0_8_valid : leaf_adv320B1Span2p47_0_8.Valid model_adv320B1Span2p47_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p47_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span2p47_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span2p47_0_9_valid : leaf_adv320B1Span2p47_0_9.Valid model_adv320B1Span2p47_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p47_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) leaf_adv320B1Span2p47_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span2p47_0_10_valid : leaf_adv320B1Span2p47_0_10.Valid model_adv320B1Span2p47_0 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span2p47_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv320B1Span2p47_0_10 (by decide +kernel)

private theorem valid_adv320B1Span2p47_0 : tree_adv320B1Span2p47_0.Valid model_adv320B1Span2p47_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span2p47_0_0_valid,leaf_adv320B1Span2p47_0_1_valid⟩,leaf_adv320B1Span2p47_0_2_valid⟩,leaf_adv320B1Span2p47_0_3_valid⟩,leaf_adv320B1Span2p47_0_4_valid⟩,leaf_adv320B1Span2p47_0_5_valid⟩,leaf_adv320B1Span2p47_0_6_valid⟩,leaf_adv320B1Span2p47_0_7_valid⟩,leaf_adv320B1Span2p47_0_8_valid⟩,leaf_adv320B1Span2p47_0_9_valid⟩,leaf_adv320B1Span2p47_0_10_valid⟩

theorem middlePrimal_replay_adv320B1Span2p47_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(131/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span2p47_0.orders model_adv320B1Span2p47_0.signs := by
    simpa only [model_adv320B1Span2p47_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span2p47_0.orders model_adv320B1Span2p47_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span2p47_0.orders model_adv320B1Span2p47_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span2p47_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span2p47_0_0_valid
    · exact cap_adv320B1Span2p47_0_1_valid
    · exact cap_adv320B1Span2p47_0_2_valid
    · exact cap_adv320B1Span2p47_0_3_valid
    · exact cap_adv320B1Span2p47_0_4_valid
    · exact cap_adv320B1Span2p47_0_5_valid
    · exact cap_adv320B1Span2p47_0_6_valid
    · exact cap_adv320B1Span2p47_0_7_valid
    · exact cap_adv320B1Span2p47_0_8_valid
    · exact cap_adv320B1Span2p47_0_9_valid
    · exact cap_adv320B1Span2p47_0_10_valid
    · exact cap_adv320B1Span2p47_0_11_valid
    · exact cap_adv320B1Span2p47_0_12_valid
  have hExtra : model_adv320B1Span2p47_0.extra.eval (chartPoint p X)≤model_adv320B1Span2p47_0.extra.bound := by
    simp only [model_adv320B1Span2p47_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span2p47_0.signs i (model_adv320B1Span2p47_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span2p47_0 p (13/4 : ℝ) (131/40:ℚ) (131/91:ℚ) supportGridAdverse375BLower320B1Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span2N64,support_adv320B1Span2p47_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span2p47_0 valid_adv320B1Span2p47_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(131/40 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span2p47_0 p ha hb X h

#print axioms solution
