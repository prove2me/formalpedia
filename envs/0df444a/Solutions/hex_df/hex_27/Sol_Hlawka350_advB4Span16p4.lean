-- Prove2me | solution 1 for Hlawka350.advB4Span16p4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:25:24.972939+00:00
-- url     : https://prove2.me/submissions/c1388408-a6da-4013-8d37-1c6a5e8499a4

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB4Span16N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10214199798441, 10214199798444), (10429612370541, 10429612370544), (10646226050890, 10646226050893),
  (10864029459222, 10864029459225), (11083011489340, 11083011489343), (11303161298628, 11303161298631), (11524468298110, 11524468298113),
  (11746922143016, 11746922143019), (11970512723829, 11970512723832), (12195230157777, 12195230157780), (12421064780743, 12421064780746),
  (12648007139569, 12648007139572), (12876047984731, 12876047984734), (13105178263355, 13105178263358), (13335389112564, 13335389112567),
  (13566671853128, 13566671853131), (13799017983410, 13799017983413), (14032419173572, 14032419173575), (14266867260054, 14266867260057),
  (14502354240279, 14502354240282), (14738872267600, 14738872267603), (14976413646457, 14976413646460), (15214970827743, 15214970827746),
  (15454536404359, 15454536404362), (15695103106957, 15695103106960), (15936663799856, 15936663799859), (16179211477125, 16179211477128),
  (16422739258817, 16422739258820), (16667240387358, 16667240387361), (16912708224075, 16912708224078), (17159136245858, 17159136245861),
  (17406518041954, 17406518041957), (17654847310874, 17654847310877), (17904117857424, 17904117857427), (18154323589843, 18154323589846),
  (18405458517049, 18405458517052), (18657516745978, 18657516745981), (18910492479029, 18910492479032), (19164380011592, 19164380011595),
  (19419173729669, 19419173729672), (19674868107571, 19674868107574), (19931457705706, 19931457705709), (20188937168432, 20188937168435),
  (20447301221987, 20447301221990), (20706544672492, 20706544672495), (20966662404019, 20966662404022), (21227649376716, 21227649376719),
  (21489500625005, 21489500625008), (21752211255832, 21752211255835), (22015776446971, 22015776446974), (22280191445389, 22280191445392),
  (22545451565657, 22545451565660), (22811552188415, 22811552188418), (23078488758880, 23078488758883), (23346256785405, 23346256785408),
  (23614851838078, 23614851838081), (23884269547368, 23884269547371), (24154505602805, 24154505602808), (24425555751709, 24425555751712),
  (24697415797943, 24697415797946), (24970081600719, 24970081600722), (25243549073426, 25243549073429), (25517814182494, 25517814182497),
  (25792872946299, 25792872946302)
]

def supportGridAdverse375BLowerB4Span16N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB4Span16N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB4Span16N64 : supportGridAdverse375BLowerB4Span16N64.Valid (149/109:ℚ) (149/109:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (37/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2060337413637/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (279353823597/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12060337413637/10000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12060337413637/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(37/10:ℚ)) ⟨12060337413637, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6728553265811/5000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6728553265811/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(37/10:ℚ)) ⟨6728553265811, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (37/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(134953/100000:ℚ),(1978521/1000000:ℚ),(743101/1000000:ℚ),(2060337413637/10000000000000:ℚ),(279353823597/2000000000000:ℚ)⟩
private def cap_adv350B4Span16_4_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127741/20000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_0_valid : cap_adv350B4Span16_4_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9829564111137/10000000000000:ℚ),(635967/100000000:ℚ),(7456141/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_1_valid : cap_adv350B4Span16_4_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9829564111137/10000000000000:ℚ),(7456141/100000000:ℚ),(635967/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_2_valid : cap_adv350B4Span16_4_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_2) (p:=(37/10:ℚ)) (caps:=![⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(127741/20000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_3_valid : cap_adv350B4Span16_4_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_4_valid : cap_adv350B4Span16_4_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(4030653/100000000:ℚ),(7456141/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_5_valid : cap_adv350B4Span16_4_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_5) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_6_valid : cap_adv350B4Span16_4_6.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_6) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(7456141/100000000:ℚ),(4030653/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_7_valid : cap_adv350B4Span16_4_7.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_7) (p:=(37/10:ℚ)) (caps:=![⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_8_valid : cap_adv350B4Span16_4_8.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_8) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_9_valid : cap_adv350B4Span16_4_9.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_9) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_10_valid : cap_adv350B4Span16_4_10.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_10) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_11_valid : cap_adv350B4Span16_4_11.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_11) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_12_valid : cap_adv350B4Span16_4_12.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_12) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_13_valid : cap_adv350B4Span16_4_13.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_13) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span16_4_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span16_4_14_valid : cap_adv350B4Span16_4_14.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span16_4_14) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span16_4 : ChartReplay 64 118 15 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span16N64 (by decide) (149/109:ℚ) 565942408777724074521084507478714634194702331188227926647011700885380327974044494971960526782071540092262550109168690440541379067330276892094153327878664857109161882726620927132829117985805279769242549545408956627168708823765046078448513556878990267212299849999276729919992119074616360361077160673487323588126809226028483703031362136037112818790477026877580328272575105056545935547637695177927353312282784059286625920748032556091855852880379852324946955757614658204307812437386239467113470698963927852485596913324641810218140782153844949281412548507394339777558358175819063120551379907111227362948343632535086641365837083398457351662624725404307636235093306815187853045260546492626329973621323084363398384963266405135644814152522311198939545896131105070584500518450715344578894218742329031109887932754983378849515551151665229505280191301088660053105835095681155118248245859232693876644344923581616314600658074287672239553941632986413355190581319359915185144115068528637017933068001976220841071038040559807473713788963533254280106506730061271443174616315110264188012041701628013190984122182404901904431145818973576250443108483122045636172002689084017023156037644063064042782431470485264525691485278381463032692656934543294463920602399302788396307418261138779078437205019368835199577111280628323644581795954081155567966913497711452431016836473414310649307668187563170899482938353073667637331702897771081659013167715141537974494918323365783533350304016789475936499981672029867538544027225918345328274229788431326852637282957019707397060362247166636710143393916598200681025152791825265506281308053676014358771824012233860930575273501998293335382048606643211272067866209713703116828710013859395252886976548578513494431748467976082621858137520843477910975412447823812853200993217441923980120888711758681004745853219152659313647755016484160197623105246144015153057153653295299549967418034628515367601870446524156908334755712775757570167215555885459798818424769610432301811419427115610471331348362787348855741959967843846114806118802950395730506278309536715617387274723259942032771576740411286215881724659682093699346860860062032189627917867631761903419350841283502149558206703438290130266698819533533688014899739611060741518666025121972421305895225024712361764873565466045064030416277842981755940961633753629795117517088497966190094664138634511359764489043796562663791740092259277255951468826910350431994643333870154275935540172060380732900171698054821401303745714653464765068818687026145587768888401612344916794833700222084443589320073500661231455453379927041281253315384046174280631036658983378513711625153006580664597143276740374716087436238652424555775837388738914743506097110261090700404762365343002914694888166027537627605087113996561255718713035733938925381994778363724994645290089706814310784886918835165437665301503550099511520037288180387513192481647264502416636183655312997169645212839051697861559551102467886022794309122194728678557514445172171528996744166959160964461709691849349206155329861930133962933940587382333610149628648788173530162016577424 j.val
  caps := ![cap_adv350B4Span16_4_0,cap_adv350B4Span16_4_1,cap_adv350B4Span16_4_2,cap_adv350B4Span16_4_3,cap_adv350B4Span16_4_4,cap_adv350B4Span16_4_5,cap_adv350B4Span16_4_6,cap_adv350B4Span16_4_7,cap_adv350B4Span16_4_8,cap_adv350B4Span16_4_9,cap_adv350B4Span16_4_10,cap_adv350B4Span16_4_11,cap_adv350B4Span16_4_12,cap_adv350B4Span16_4_13,cap_adv350B4Span16_4_14]
  extra := asRow 0 0

private def leaf_adv350B4Span16_4_0 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4422060654572197198189425041596842848329672539191608186839477926593103789134851560276580219048152413593728069371533133980569623797502828970971638921193719885235929734610083845356817722191940149421380959052691457009509686970687991687621230818848898 (-2546592157378224159/500000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_1 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4375479182043736504595128717997575979751396452848309571462822457911473509001100071481877934778455318035442189533892626845419927641449783182563679662713213994160262087543574415477836823362130794829401258899052963836385977671821708790926287797452930 (-1259883338665540887/250000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_2 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4402440100244242204999804347920151759393075564984048463418023248927317507194030803969324434254447502627836763159356798850679895724298025458658516720827801049576834785006286059041729976150896804398429750347970271998151051548286235802133522278912128 (-1267646501156812407/250000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_3 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4394220912906983091082474062551577714701502610823459950687962319906727273392546941331193091801874006610596326904980450779301997869640285511600868760276055192246611686151124529991022554051216260454965797755543109931496883599100914172039209282388098 (-2530559692018499517/500000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_4 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4304223581655138357577748955889337613022008856307922926793980949566532193172484994201666022363267214084287228110466318213809174651039147979013189661331538014661047524482551789790874066606755069376010735318098074644940009450267377228464718040916098 (-1239365868571309443/250000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_5 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4410745138267325796605737641654373271573223131074356654967894230965348077674519913672129840202133263117647919907342139991106914854497970272485905595292154900992421226581715523575634492314824519001916071402436320199932363026342081942634230688030850 (-317509469165816169/62500000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_6 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4424111589948935581440280073879674002774448366597634491310304976949048110228143698853542854834793070650366162903226709621674850683931049430260406409004507852258372844208189637037928130680611774878019498046918381740861229056151117527763650895069314 (-636943311836892321/125000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_7 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4373158035800878206849129039292295463557916485946547942937818689935206760931479093510259368885677560850253764773082104936694884990720959772344621292667531973332109270314211039955864279976931753494431473677947187969927710376245322711112991338725506 (-2518429930952339619/500000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_8 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4324473768455304081347275524780206637515480200711672475966276204341382776908357441600047467536034288809910832975335595134397340849503810759760881242138047136993506733482758040843418436628275157107052754247240795107238348883565579394786314738040962 (-9961573903406049/2000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_9 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4329432635344994337333774675583227816121340805915514050219573613683595394521245083661882356912730892483147324625689459301329684814325805957078055892325000992323066292744945805507805874797346984575215349188822354574657492194617780857029690315370626 (-1246624602439500507/250000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_10 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4238108890159634597478317770035513970564029537851411517136263000124460094865486238538718231029436047491852307761587916913523674951340272928291756468254582697178276878524511073972599154489693183694210508439097759863343490550087413407840100994805890 (-48813147549861057/10000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_11 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4397381655935892749353511718709898562170544310337049987828958861826237826776147744915575706971990054422716192458289922192852060382771293338003566857582272956381655120707860787292727390967398138873601627829531735564059995711020275064984887463051394 (-50647598969431269/10000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_12 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4355081960315939325278764127002576487666258122170744235748146472618729966856136696713601196922560442207384989870803080822667578402662218412920274930396979231620199827785109672698060332171091935745069567977156371559469336099307809630300512271773826 (-250802026735504323/50000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_13 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4018406045426559267072220702391907423385679646158717348301390695486892205771453414284074806765246831979922726022038247745629850589848231493949833295247242145790107498784878812730067630503637759409490282672379033054916675107467966496802644571783298 (-2444290762664474067/500000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_14 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4010634370417312312430667751812053819766861987221140501059110826242086612720758657632434825494824908353901892424575663942957951303348246538160960729532541694892237706831469174825002543499252562135474693241996237220428722639318190169951837163131149 (-2538540242172145617/500000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_15 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 3195452597351559575031312968519704214000428580217675065203433081258928120477772456152576336692132367258362613163735079187924070554674461303177714362513538757179147365329826596334546804302168923203385356445201831592269650964217626540446571449975310 (-1236794229264417633/250000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_16 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4286462048913525703196471024426164117264373684487259177457507985990279844754656322871529487923176587422062967005597121113795283025414714604327354249151650050025729734364795256445016167589108948174138522711846268039568390560150626248309603183603842 (-1234251585703344417/250000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_17 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4278675943904295134120717012494338997941320784768629136819070513681859672070371972399689797573729390178201093313795285080577502149131095382445773762331494404458935671677436976393311560615901969079778251026522818966158873032486496210587898385547394 (-99662521136431950069/20000000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_18 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 4135747236864034651369383454626881257626988520627010410907126989123293220958766368032840756658522211116190141076536186100773770102276146160913392065824248820136083128933945063110895126345300783860695852530304836186897060173671646408837202394468619 (-2457266832323030188491/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_19 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 3775227570286862934416243035109476713100498769016633630180763882749003226056929012757468564508570283294303990488127610568947603850789860152921084909154772191316527769088835124222390780247807969830350575286522185806777052031795077185316435384049794 (-2534955955190314617/500000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_20 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 3830096577300520810439770271922996889763999089366709962031034331189635244739966299159769624075171212352225017308799688607674876401892530896023148246646634236852774587419100189633643437937261610167548394985393339268411485865000068615550333862568066 (-1272525707921125491/250000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_21 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 2888361855045994639152028882780561872117668328379200361284823076683101301678589570020599041065602324795722119323342790633715518501231514971848483118653396574579026226839632653327272625476235508286581315337995600647111228804730976287905958716408334 (-76966010589330461541/15625000000000000000:ℚ) true)
private def leaf_adv350B4Span16_4_22 : ReplayLeaf 118 15 := (decodeReplayLeaf 16 2629287354436940688972798621264053751756721034006191025423516538350633916194868498957473322019181205039253066513173381823921810826019827410125085217327546539551537585915018319698294449695007697454465278315457579131856459263046979912554523985609230 (-308307354757348155249/62500000000000000000:ℚ) true)

private def tree_adv350B4Span16_4 : ChartTree 118 15 :=
  .split 2 true
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 2 false
            (.split 0 false
              (.split 1 false
                (.split 2 false
                  (.split 0 true
                    (.split 1 true
                      (.split 0 false
                        (.split 2 true
                          (.leaf leaf_adv350B4Span16_4_0)
                          (.leaf leaf_adv350B4Span16_4_1))
                        (.leaf leaf_adv350B4Span16_4_2))
                      (.leaf leaf_adv350B4Span16_4_3))
                    (.leaf leaf_adv350B4Span16_4_4))
                  (.leaf leaf_adv350B4Span16_4_5))
                (.leaf leaf_adv350B4Span16_4_6))
              (.leaf leaf_adv350B4Span16_4_7))
            (.leaf leaf_adv350B4Span16_4_8))
          (.split 2 false
            (.leaf leaf_adv350B4Span16_4_9)
            (.leaf leaf_adv350B4Span16_4_10)))
        (.leaf leaf_adv350B4Span16_4_11))
      (.split 1 true
        (.split 2 false
          (.leaf leaf_adv350B4Span16_4_12)
          (.leaf leaf_adv350B4Span16_4_13))
        (.split 2 false
          (.leaf leaf_adv350B4Span16_4_14)
          (.leaf leaf_adv350B4Span16_4_15))))
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.leaf leaf_adv350B4Span16_4_16)
            (.leaf leaf_adv350B4Span16_4_17))
          (.leaf leaf_adv350B4Span16_4_18))
        (.leaf leaf_adv350B4Span16_4_19))
      (.split 1 true
        (.leaf leaf_adv350B4Span16_4_20)
        (.split 2 false
          (.leaf leaf_adv350B4Span16_4_21)
          (.leaf leaf_adv350B4Span16_4_22))))

private theorem support_adv350B4Span16_4 : ∀ j, ((model_adv350B4Span16_4.support j).witness).Valid supportGridAdverse375BLowerB4Span16N64 (149/109:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span16_4_0_valid : leaf_adv350B4Span16_4_0.Valid model_adv350B4Span16_4 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_adv350B4Span16_4_0 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_1_valid : leaf_adv350B4Span16_4_1.Valid model_adv350B4Span16_4 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_adv350B4Span16_4_1 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_2_valid : leaf_adv350B4Span16_4_2.Valid model_adv350B4Span16_4 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B4Span16_4_2 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_3_valid : leaf_adv350B4Span16_4_3.Valid model_adv350B4Span16_4 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B4Span16_4_3 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_4_valid : leaf_adv350B4Span16_4_4.Valid model_adv350B4Span16_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B4Span16_4_4 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_5_valid : leaf_adv350B4Span16_4_5.Valid model_adv350B4Span16_4 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B4Span16_4_5 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_6_valid : leaf_adv350B4Span16_4_6.Valid model_adv350B4Span16_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv350B4Span16_4_6 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_7_valid : leaf_adv350B4Span16_4_7.Valid model_adv350B4Span16_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B4Span16_4_7 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_8_valid : leaf_adv350B4Span16_4_8.Valid model_adv350B4Span16_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B4Span16_4_8 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_9_valid : leaf_adv350B4Span16_4_9.Valid model_adv350B4Span16_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 2 false false) leaf_adv350B4Span16_4_9 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_10_valid : leaf_adv350B4Span16_4_10.Valid model_adv350B4Span16_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true).bisect 2 false true) leaf_adv350B4Span16_4_10 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_11_valid : leaf_adv350B4Span16_4_11.Valid model_adv350B4Span16_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B4Span16_4_11 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_12_valid : leaf_adv350B4Span16_4_12.Valid model_adv350B4Span16_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false) leaf_adv350B4Span16_4_12 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_13_valid : leaf_adv350B4Span16_4_13.Valid model_adv350B4Span16_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true) leaf_adv350B4Span16_4_13 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_14_valid : leaf_adv350B4Span16_4_14.Valid model_adv350B4Span16_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_adv350B4Span16_4_14 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_15_valid : leaf_adv350B4Span16_4_15.Valid model_adv350B4Span16_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_adv350B4Span16_4_15 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_16_valid : leaf_adv350B4Span16_4_16.Valid model_adv350B4Span16_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_adv350B4Span16_4_16 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_17_valid : leaf_adv350B4Span16_4_17.Valid model_adv350B4Span16_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_adv350B4Span16_4_17 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_18_valid : leaf_adv350B4Span16_4_18.Valid model_adv350B4Span16_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B4Span16_4_18 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_19_valid : leaf_adv350B4Span16_4_19.Valid model_adv350B4Span16_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 1 true true) leaf_adv350B4Span16_4_19 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_20_valid : leaf_adv350B4Span16_4_20.Valid model_adv350B4Span16_4 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true false) leaf_adv350B4Span16_4_20 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_21_valid : leaf_adv350B4Span16_4_21.Valid model_adv350B4Span16_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false) leaf_adv350B4Span16_4_21 (by decide +kernel)
private theorem leaf_adv350B4Span16_4_22_valid : leaf_adv350B4Span16_4_22.Valid model_adv350B4Span16_4 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span16_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_adv350B4Span16_4_22 (by decide +kernel)

private theorem valid_adv350B4Span16_4 : tree_adv350B4Span16_4.Valid model_adv350B4Span16_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B4Span16_4_0_valid,leaf_adv350B4Span16_4_1_valid⟩,leaf_adv350B4Span16_4_2_valid⟩,leaf_adv350B4Span16_4_3_valid⟩,leaf_adv350B4Span16_4_4_valid⟩,leaf_adv350B4Span16_4_5_valid⟩,leaf_adv350B4Span16_4_6_valid⟩,leaf_adv350B4Span16_4_7_valid⟩,leaf_adv350B4Span16_4_8_valid⟩,⟨leaf_adv350B4Span16_4_9_valid,leaf_adv350B4Span16_4_10_valid⟩⟩,leaf_adv350B4Span16_4_11_valid⟩,⟨⟨leaf_adv350B4Span16_4_12_valid,leaf_adv350B4Span16_4_13_valid⟩,⟨leaf_adv350B4Span16_4_14_valid,leaf_adv350B4Span16_4_15_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350B4Span16_4_16_valid,leaf_adv350B4Span16_4_17_valid⟩,leaf_adv350B4Span16_4_18_valid⟩,leaf_adv350B4Span16_4_19_valid⟩,⟨leaf_adv350B4Span16_4_20_valid,⟨leaf_adv350B4Span16_4_21_valid,leaf_adv350B4Span16_4_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span16_4 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(149/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span16_4.orders model_adv350B4Span16_4.signs := by
    simpa only [model_adv350B4Span16_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span16_4.orders model_adv350B4Span16_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span16_4.orders model_adv350B4Span16_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span16_4.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span16_4_0_valid
    · exact cap_adv350B4Span16_4_1_valid
    · exact cap_adv350B4Span16_4_2_valid
    · exact cap_adv350B4Span16_4_3_valid
    · exact cap_adv350B4Span16_4_4_valid
    · exact cap_adv350B4Span16_4_5_valid
    · exact cap_adv350B4Span16_4_6_valid
    · exact cap_adv350B4Span16_4_7_valid
    · exact cap_adv350B4Span16_4_8_valid
    · exact cap_adv350B4Span16_4_9_valid
    · exact cap_adv350B4Span16_4_10_valid
    · exact cap_adv350B4Span16_4_11_valid
    · exact cap_adv350B4Span16_4_12_valid
    · exact cap_adv350B4Span16_4_13_valid
    · exact cap_adv350B4Span16_4_14_valid
  have hExtra : model_adv350B4Span16_4.extra.eval (chartPoint p X)≤model_adv350B4Span16_4.extra.bound := by
    simp only [model_adv350B4Span16_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span16_4.signs i (model_adv350B4Span16_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span16_4 p (37/10 : ℝ) (149/40:ℚ) (149/109:ℚ) supportGridAdverse375BLowerB4Span16N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span16N64,support_adv350B4Span16_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span16_4 valid_adv350B4Span16_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(149/40 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,false]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span16_4 p ha hb X h

#print axioms solution
