-- Prove2me | solution 1 for Hlawka350.advB0Span2p18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:52:35.035496+00:00
-- url     : https://prove2.me/submissions/c9b56712-da0f-46b2-932f-4e0704f0b8d1

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10218188848498, 10218188848501), (10437698091100, 10437698091103), (10658515530170, 10658515530173),
  (10880629261682, 10880629261685), (11104027663924, 11104027663927), (11328699386796, 11328699386799), (11554633341661, 11554633341664),
  (11781818691713, 11781818691716), (12010244842831, 12010244842834), (12239901434882, 12239901434885), (12470778333457, 12470778333460),
  (12702865621994, 12702865621997), (12936153594288, 12936153594291), (13170632747346, 13170632747349), (13406293774572, 13406293774575),
  (13643127559271, 13643127559274), (13881125168442, 13881125168445), (14120277846845, 14120277846848), (14360577011341, 14360577011344),
  (14602014245461, 14602014245464), (14844581294229, 14844581294232), (15088270059188, 15088270059191), (15333072593648, 15333072593651),
  (15578981098122, 15578981098125), (15825987915954, 15825987915957), (16074085529126, 16074085529129), (16323266554233, 16323266554236),
  (16573523738611, 16573523738614), (16824849956627, 16824849956630), (17077238206111, 17077238206114), (17330681604917, 17330681604920),
  (17585173387627, 17585173387630), (17840706902370, 17840706902373), (18097275607764, 18097275607767), (18354873069972, 18354873069975),
  (18613492959856, 18613492959859), (18873129050251, 18873129050254), (19133775213319, 19133775213322), (19395425418007, 19395425418010),
  (19658073727593, 19658073727596), (19921714297314, 19921714297317), (20186341372078, 20186341372081), (20451949284254, 20451949284257),
  (20718532451538, 20718532451541), (20986085374885, 20986085374888), (21254602636517, 21254602636520), (21524078897990, 21524078897993),
  (21794508898328, 21794508898331), (22065887452216, 22065887452219), (22338209448252, 22338209448255), (22611469847250, 22611469847253),
  (22885663680601, 22885663680604), (23160786048686, 23160786048689), (23436832119331, 23436832119334), (23713797126317, 23713797126320),
  (23991676367932, 23991676367935), (24270465205566, 24270465205569), (24550159062348, 24550159062351), (24830753421827, 24830753421830),
  (25112243826685, 25112243826688), (25394625877494, 25394625877497), (25677895231506, 25677895231509), (25962047601475, 25962047601478),
  (26247078754522, 26247078754525)
]

def supportGridAdverse375BLowerB0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB0Span2N64 : supportGridAdverse375BLowerB0Span2N64.Valid (71/51:ℚ) (71/51:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩
private def cap_adv350B0Span2_44_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_0_valid : cap_adv350B0Span2_44_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(890377/100000000:ℚ),(890377/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_1_valid : cap_adv350B0Span2_44_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9799572685057/10000000000000:ℚ),(44273/5000000:ℚ),(890747/10000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_2_valid : cap_adv350B0Span2_44_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(890377/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_3_valid : cap_adv350B0Span2_44_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9799572685057/10000000000000:ℚ),(890747/10000000:ℚ),(44273/5000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_4_valid : cap_adv350B0Span2_44_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_4) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(890747/10000000:ℚ),(4872883/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_5_valid : cap_adv350B0Span2_44_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_5) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(890377/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_6_valid : cap_adv350B0Span2_44_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(4872883/100000000:ℚ),(890747/10000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_7_valid : cap_adv350B0Span2_44_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_8_valid : cap_adv350B0Span2_44_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_8) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_9_valid : cap_adv350B0Span2_44_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_9) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_10_valid : cap_adv350B0Span2_44_10.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_10) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_11_valid : cap_adv350B0Span2_44_11.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_11) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_12_valid : cap_adv350B0Span2_44_12.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_12) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_13_valid : cap_adv350B0Span2_44_13.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_13) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_44_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_44_14_valid : cap_adv350B0Span2_44_14.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_44_14) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_44 : ChartReplay 64 104 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 4209241041314597207397783383350665937585254782897013577049167892923022828343258424814145934499855636670196025216061222791005578657516797264537550584102127718615763791461507547073480266760460432638452901830782362336315025978504610958700989361654292878273886666864685531456317172138570313068184921797718861768005204719312559748065471295940717950774311293961533116209595361764259713901363904315339119937458970624059546929814412781813678891456841111226790770483453133508583036240978834817959361103193388923784851586721087913915380147526232054934532196833261231981991885673614889579313791923095911355917307506203955419074962193181908159794075429034471969974110354881078794877671403619414393999563510525427872973154550460100556380007101579438003309350634320616582499420476261586923901797280603708528888240533717296356303927646420585276465876647480596438317686898470293782686044919537271480790254129478064975690935892061678083161936733291791494871952329934468318438537491856155517918232273499781279697421664204974403988609470404346180238642387058891571442931330840725677213043686453513740729682629195713273963594681811302002406494887941212430823953306256321608480081428874030453648679515487905075973150639703264832169030754091423035904826809113744094544885386072749059200737631131290564774679419128728690594544495065797410791818046900081257803303362652351288296090153102276124261149158569186430378809272220747094687005486598042308145788237651541885367380753855388984387264819317566177859020798340450615370767902664106343522744732933405153573564279163946407873738119465624514432752293405713927795334689917735144547742328716051440763151729420948073702568445455129615028190310918108983097999359914192678681047764417629589591433571796605077454722891937404235130547734820948171254826179600872370538890900963631654700082165902183633073592162340771388238310533265418815603252548310571569587051885828235125228656346715101313733554586920786035347591102186606579072886064288482760602939222276553511457656176267721530526634526370558811717665434612853899739106220210214378781387195011885572531791015520907371461808889855678289596718244527391543337314949845450033557854938776542070682261461891182899178533061940588159320760427911497159719197131957079986275445901624855195550135516420593653253738044865914310841633578610109140748844220211763303554736363432783844449404597324392891084647110679762132339815563930517815034215642453502443148111212687776919661638022694299054891398923894394744194783850800766123957349676173617763105113476956217400267955319159918164545544235786090739292735510767132486922254189714895580195087836804408150729145889914770461605201045742006060397407614177144214879077744925020443290699817 j.val
  caps := ![cap_adv350B0Span2_44_0,cap_adv350B0Span2_44_1,cap_adv350B0Span2_44_2,cap_adv350B0Span2_44_3,cap_adv350B0Span2_44_4,cap_adv350B0Span2_44_5,cap_adv350B0Span2_44_6,cap_adv350B0Span2_44_7,cap_adv350B0Span2_44_8,cap_adv350B0Span2_44_9,cap_adv350B0Span2_44_10,cap_adv350B0Span2_44_11,cap_adv350B0Span2_44_12,cap_adv350B0Span2_44_13,cap_adv350B0Span2_44_14]
  extra := asRow 0 0

private def leaf_adv350B0Span2_44_0 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 4028229046516514564234778656201112635019992568465271533663708122655055803361453230805193356180695244537666164388759979328193081164519462484986387877005913986369165884296975396502178739487641309289121998700994932466588977420207178265857842835513474 (-72493469115809786901/15625000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_1 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 3975900422767126921824320830204692110408419120800406654097125373451502647490750720202017816630144346285437779284362670071998627438500873082596983519157599682665671519680480091957412555142391639180148816200323918104626759038356105788516624517886082 (-1144827895846326411/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_2 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 4013222940504632490929685578034746221378444452444969169810071647788690209552451462259354006132574746453305048304404610588257442435484686796184022535279670386868042677194880940627776800020082832980516579497021168033040847158049168277300437604098178 (-46222984574458887/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_3 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 4005667168509581287972354047913453388032617746123061216491663764747664636039124963076941175664680645063697541000507624570054575278950419330326431592683862592410496607356010150855976207585957785722100535018227342953151057384577316154535398704705666 (-1153398979870073589/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_4 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 4012929678104242678311671808200455295545958164808777053980408759396116025862376314684446554799731838472217400998393937378438812931475601155333292150094859514568559279034694700752089624443556062066850189767807510387629256483479058780698134834409602 (-282102091392947379/61035156250000000:ℚ) true)
private def leaf_adv350B0Span2_44_5 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 3651682677015258863616874474019685249036529818748448178667234190198256723039959768592479080074707394485729254410802697236445356639357327227507936335982588464548521008275050659355040228980374055767924156728524732416703695076956644512129600850456704 (-42058882839491727/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_6 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 3346500158949410793770424234654147543560032041082861239200832871520106116858435614090361117305416282473893634533018482781478981378674747926490322954030780031194689680785793345116741061467728905937787329954405022836508455991173647521120554520522882 (-963597274173785967/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_7 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 3869475031425588793843299083234753493383783451914166318489804059870101640069099573605405842541947228801579328813312402284572307357332115779510572264622853655461729884390723930383011500029985105916024188279646611237351709000622303309340366908104838 (-139272949257820539/31250000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_8 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 3969735426673027877444822939473298268257559527466245231030840553988792737097588399871540458289266769213762553379489133074771660484498155014487089719020616104487331154708511956256467122094528956693943369532377917319910615152873701723848011364364418 (-35720397825769059/7812500000000000:ℚ) true)
private def leaf_adv350B0Span2_44_9 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 3978719273774764101635057971585597144928508550692694471710072547253378272918770859171609402477531225679874661386558923768296611119969680769608297010531890033223444521221004256970566214620937176314232110865563993995976250593045054426358627076690050 (-458255824960453533/100000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_10 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 3888099759473083315375504082232608980442077482370468021862319698459739650035863226960527984942529172902408465523948052868339582383507718424521892915116565502656749932426865532057351841930056406285311316372688708096912674616627267793817499572732429 (-447818577866923188801/100000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_11 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 3714189399670084858357577152081818784788037917662855673828524834541346337472394689160718892028035582838215537710677016130379501379575308588245538662421198931869994768391213706270851182022030388981538448078141120817750406692021781595828683357127181 (-2236018686016307457/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_12 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 3955866868295235454184362262046163752214057784115685381339819365852905150734634247481544273559324685527527347783374951352327696345450471376442008801622900312102941122590488439850745459243640146024543380856122913245641916083063568813280192409731584 (-1139059418745728517/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_13 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 3862739138689537590444692572476674383761700761789637953715366743967484897746639434823315150318525327252862372740408413788699937814618097698144915725499519630507745541060585537611503831405597116990330131431494735114581647504042879004723428575568007 (-2224488085876180239/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_14 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 3885948543410538172557383545003715503349911718986589989663854892285424045676946145219825289654483041368484139279874984139006994317237760491953756284115872152957477553753899608293637713989346605044668007727743560731855850780031688815811887973576834 (-1127066795344579791/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_15 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 3192237676705381848752681426965537928612878979151499875139260246952684359040719827909131782156100443752381072656339410503267468974679098642865479879568473307260449257887470051251336763237794621498287297658668582065247424984763615391369492069478535 (-45365228600187171/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_16 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 4014300710431209576574134483162036400933221957588675839625340160497479863242391529320473376208434215431345384458705510111025989380422521640791456243781606907732757618984609138555223467546239499240763702752507321140140097878285433405586357614755970 (-4515175578345940443/976562500000000000:ℚ) true)
private def leaf_adv350B0Span2_44_17 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 2919608222772332597960753329014780103261274830670711119027146367763697327319017819710586359076721332860007667404148431724587946997638553672524555555990323135178517686832017131379422416153196120416822874638188085383211330538939839992973993832317453 (-2312642698766604692847/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_44_18 : ReplayLeaf 104 15 := (decodeReplayLeaf 16 2286636560005592401026407608590644646051832127432558617483879710655816157798875217828480814021003513062804196798431479720542286595287371884652558900620547250903058054345934176514869662967549789070848055870473754267175990400009876061494307997188621 (-2318064434467902734361/500000000000000000000:ℚ) true)

private def tree_adv350B0Span2_44 : ChartTree 104 15 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 false
                  (.split 2 false
                    (.split 1 true
                      (.leaf leaf_adv350B0Span2_44_0)
                      (.leaf leaf_adv350B0Span2_44_1))
                    (.leaf leaf_adv350B0Span2_44_2))
                  (.leaf leaf_adv350B0Span2_44_3))
                (.leaf leaf_adv350B0Span2_44_4))
              (.leaf leaf_adv350B0Span2_44_5))
            (.leaf leaf_adv350B0Span2_44_6))
          (.leaf leaf_adv350B0Span2_44_7))
        (.leaf leaf_adv350B0Span2_44_8))
      (.split 1 true
        (.leaf leaf_adv350B0Span2_44_9)
        (.split 2 true
          (.leaf leaf_adv350B0Span2_44_10)
          (.leaf leaf_adv350B0Span2_44_11))))
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.leaf leaf_adv350B0Span2_44_12)
          (.leaf leaf_adv350B0Span2_44_13))
        (.split 1 false
          (.leaf leaf_adv350B0Span2_44_14)
          (.leaf leaf_adv350B0Span2_44_15)))
      (.split 1 false
        (.leaf leaf_adv350B0Span2_44_16)
        (.split 2 true
          (.leaf leaf_adv350B0Span2_44_17)
          (.leaf leaf_adv350B0Span2_44_18))))

private theorem support_adv350B0Span2_44 : ∀ j, ((model_adv350B0Span2_44.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_44_0_valid : leaf_adv350B0Span2_44_0.Valid model_adv350B0Span2_44 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_adv350B0Span2_44_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_1_valid : leaf_adv350B0Span2_44_1.Valid model_adv350B0Span2_44 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B0Span2_44_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_2_valid : leaf_adv350B0Span2_44_2.Valid model_adv350B0Span2_44 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B0Span2_44_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_3_valid : leaf_adv350B0Span2_44_3.Valid model_adv350B0Span2_44 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_44_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_4_valid : leaf_adv350B0Span2_44_4.Valid model_adv350B0Span2_44 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv350B0Span2_44_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_5_valid : leaf_adv350B0Span2_44_5.Valid model_adv350B0Span2_44 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B0Span2_44_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_6_valid : leaf_adv350B0Span2_44_6.Valid model_adv350B0Span2_44 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B0Span2_44_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_7_valid : leaf_adv350B0Span2_44_7.Valid model_adv350B0Span2_44 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_44_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_8_valid : leaf_adv350B0Span2_44_8.Valid model_adv350B0Span2_44 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B0Span2_44_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_9_valid : leaf_adv350B0Span2_44_9.Valid model_adv350B0Span2_44 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B0Span2_44_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_10_valid : leaf_adv350B0Span2_44_10.Valid model_adv350B0Span2_44 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B0Span2_44_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_11_valid : leaf_adv350B0Span2_44_11.Valid model_adv350B0Span2_44 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B0Span2_44_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_12_valid : leaf_adv350B0Span2_44_12.Valid model_adv350B0Span2_44 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv350B0Span2_44_12 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_13_valid : leaf_adv350B0Span2_44_13.Valid model_adv350B0Span2_44 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_44_13 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_14_valid : leaf_adv350B0Span2_44_14.Valid model_adv350B0Span2_44 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false false) leaf_adv350B0Span2_44_14 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_15_valid : leaf_adv350B0Span2_44_15.Valid model_adv350B0Span2_44 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 1 false true) leaf_adv350B0Span2_44_15 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_16_valid : leaf_adv350B0Span2_44_16.Valid model_adv350B0Span2_44 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false false) leaf_adv350B0Span2_44_16 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_17_valid : leaf_adv350B0Span2_44_17.Valid model_adv350B0Span2_44 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true false) leaf_adv350B0Span2_44_17 (by decide +kernel)
private theorem leaf_adv350B0Span2_44_18_valid : leaf_adv350B0Span2_44_18.Valid model_adv350B0Span2_44 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_44) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_adv350B0Span2_44_18 (by decide +kernel)

private theorem valid_adv350B0Span2_44 : tree_adv350B0Span2_44.Valid model_adv350B0Span2_44 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_44_0_valid,leaf_adv350B0Span2_44_1_valid⟩,leaf_adv350B0Span2_44_2_valid⟩,leaf_adv350B0Span2_44_3_valid⟩,leaf_adv350B0Span2_44_4_valid⟩,leaf_adv350B0Span2_44_5_valid⟩,leaf_adv350B0Span2_44_6_valid⟩,leaf_adv350B0Span2_44_7_valid⟩,leaf_adv350B0Span2_44_8_valid⟩,⟨leaf_adv350B0Span2_44_9_valid,⟨leaf_adv350B0Span2_44_10_valid,leaf_adv350B0Span2_44_11_valid⟩⟩⟩,⟨⟨⟨leaf_adv350B0Span2_44_12_valid,leaf_adv350B0Span2_44_13_valid⟩,⟨leaf_adv350B0Span2_44_14_valid,leaf_adv350B0Span2_44_15_valid⟩⟩,⟨leaf_adv350B0Span2_44_16_valid,⟨leaf_adv350B0Span2_44_17_valid,leaf_adv350B0Span2_44_18_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_44 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_44.orders model_adv350B0Span2_44.signs := by
    simpa only [model_adv350B0Span2_44,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_44.orders model_adv350B0Span2_44.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_44.orders model_adv350B0Span2_44.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_44.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_44_0_valid
    · exact cap_adv350B0Span2_44_1_valid
    · exact cap_adv350B0Span2_44_2_valid
    · exact cap_adv350B0Span2_44_3_valid
    · exact cap_adv350B0Span2_44_4_valid
    · exact cap_adv350B0Span2_44_5_valid
    · exact cap_adv350B0Span2_44_6_valid
    · exact cap_adv350B0Span2_44_7_valid
    · exact cap_adv350B0Span2_44_8_valid
    · exact cap_adv350B0Span2_44_9_valid
    · exact cap_adv350B0Span2_44_10_valid
    · exact cap_adv350B0Span2_44_11_valid
    · exact cap_adv350B0Span2_44_12_valid
    · exact cap_adv350B0Span2_44_13_valid
    · exact cap_adv350B0Span2_44_14_valid
  have hExtra : model_adv350B0Span2_44.extra.eval (chartPoint p X)≤model_adv350B0Span2_44.extra.bound := by
    simp only [model_adv350B0Span2_44,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_44.signs i (model_adv350B0Span2_44.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_44 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_44,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_44 valid_adv350B0Span2_44
private def cap_adv350B0Span2_45_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_45_10_valid : cap_adv350B0Span2_45_10.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_45_10) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_45 : ChartReplay 64 50 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 5459444408812544317436312532932431646764710977651005472116428038333143967546226279456942342092501028891951206499424293587339223076689520806358763559316775769894711747087113264938402255061686819599285991840493045494851937253741250458295197309527486304722386693935881317378773634796767880909894451232352390295645531347496629746767899360639612076325797430526352657435246085996813150057087434709905683628378912781585209324763057512761693865254269281695183732178230329204488704053781508686618990678103746735619484629033040573562597837796453472190944850762769036501133672280657472539243827174178186884522442249700170921329527850300061889288500481369395484132608614969069486937737295810717284228930272191573184089921414084168228692995429436083183501622275526588073803107282935474683894680864586703141980223929410117109467842102159722109964315227151262503800698061539306934688160504797195686299690145760322089245184559154108008975178710661330013799986993229294130192775554674761381701649079341926144528134511038428986582354224913168284482296380180588463817756820058204786341942559108317701669248280261979124489174872127597849529157202660184005695973754773821185645857915896471720998672563625276627939807176583920967350126573506208701985772833437265507003235883929059068685917448196422503657926566866859 j.val
  caps := ![cap_adv350B0Span2_44_12,cap_adv350B0Span2_44_3,cap_adv350B0Span2_44_1,cap_adv350B0Span2_44_4,cap_adv350B0Span2_44_7,cap_adv350B0Span2_44_5,cap_adv350B0Span2_44_0,cap_adv350B0Span2_44_14,cap_adv350B0Span2_44_10,cap_adv350B0Span2_44_8,cap_adv350B0Span2_45_10,cap_adv350B0Span2_44_11,cap_adv350B0Span2_44_9]
  extra := asRow 0 0

private def leaf_adv350B0Span2_45_0 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 4028250665469558841193999007533151989148596799248561025110427109044902680499097385285092628969141128204110039182548632544088460386120400617905616238062546709560725101150846310431062193291832458066745209295277053446820420342864897010308074284810496 (-289975433553775476507/62500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_45_1 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 4010357621771416591534416912761123984141974901233249384728184475637605555867733130107900613391305699073086436397896550108071826758819985082170879794845186954756233568593903074002968863303935294177105189041503597811681604965769579392066738006479104 (-2309499157831644789837/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_45_2 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 3892791332752968615716231689493720698688956143875715132110126596958851984125722873579565946171884216053080213634487959761177742998786599622464241372197880467797403063138876962206799027617860470362067455781388634980124797786175926274769645094039680 (-2241794615322798441/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_45_3 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 3994547238612430255546351700511821271844246021682422301886559829493560303271912140030044418868349030588607654670787636506721745571957698839795509915733384378628664689768004535692482038968724139587363052106951094704599642434306456036070496727543938 (-1150197092521156371/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_45_4 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 3575824844321405868402165161694193646309854176760705930021804566125877557061856326561910781194231231608363846716658721776587299265910720691627533864477058248756551936574559316875416672685251898816019713669178023608194191348496079258754979354648704 (-2059258846073741384241/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_45_5 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 3796857358854418771423934653973386237669298950235132138486679705806032836695770864437393761228921540478859646551661867399457542748027728784409873685325197039486392615775284255920729548082401363550815141799480483404969615365864671165827844525858946 (-5466369619633179/1250000000000000:ℚ) true)
private def leaf_adv350B0Span2_45_6 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 3999854222739993138994530679100068314310822126485162966948770489946469227978074928884297102307941720081557423113507340365496152403506003440988738275589477950973697042146629108764058019678220349618603773619983679990745492592254914053491070904402432 (-2303450446300204911/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_45_7 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 4028230661426260283610192847624073229842754974759708778183473828790360580438920928320917322634879260231057722541544183633637836518019529967480896565119456133341896387575657230254779231709179330155341390126941321396256704130707678579101046697660548 (-2319791963866745037/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_45_8 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 3922862931780275095270484021580492339962081344344759927532724555934755339154522856538658289284426307197940063545169002975998262891434090930677776675664245974083550250337596281926030134156070866528852967224101868750011469429062570743517787630768256 (-2259112393599445437/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_45 : ChartTree 50 13 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.split 1 false
              (.split 2 true
                (.split 2 false
                  (.leaf leaf_adv350B0Span2_45_0)
                  (.leaf leaf_adv350B0Span2_45_1))
                (.leaf leaf_adv350B0Span2_45_2))
              (.leaf leaf_adv350B0Span2_45_3))
            (.leaf leaf_adv350B0Span2_45_4))
          (.leaf leaf_adv350B0Span2_45_5))
        (.leaf leaf_adv350B0Span2_45_6))
      (.leaf leaf_adv350B0Span2_45_7))
    (.leaf leaf_adv350B0Span2_45_8)

private theorem support_adv350B0Span2_45 : ∀ j, ((model_adv350B0Span2_45.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_45_0_valid : leaf_adv350B0Span2_45_0.Valid model_adv350B0Span2_45 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_45) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350B0Span2_45_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_45_1_valid : leaf_adv350B0Span2_45_1.Valid model_adv350B0Span2_45 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_45) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B0Span2_45_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_45_2_valid : leaf_adv350B0Span2_45_2.Valid model_adv350B0Span2_45 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_45) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B0Span2_45_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_45_3_valid : leaf_adv350B0Span2_45_3.Valid model_adv350B0Span2_45 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_45) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B0Span2_45_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_45_4_valid : leaf_adv350B0Span2_45_4.Valid model_adv350B0Span2_45 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_45) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B0Span2_45_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_45_5_valid : leaf_adv350B0Span2_45_5.Valid model_adv350B0Span2_45 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B0Span2_45_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_45_6_valid : leaf_adv350B0Span2_45_6.Valid model_adv350B0Span2_45 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B0Span2_45_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_45_7_valid : leaf_adv350B0Span2_45_7.Valid model_adv350B0Span2_45 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_45) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_45_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_45_8_valid : leaf_adv350B0Span2_45_8.Valid model_adv350B0Span2_45 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_45) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B0Span2_45_8 (by decide +kernel)

private theorem valid_adv350B0Span2_45 : tree_adv350B0Span2_45.Valid model_adv350B0Span2_45 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_45_0_valid,leaf_adv350B0Span2_45_1_valid⟩,leaf_adv350B0Span2_45_2_valid⟩,leaf_adv350B0Span2_45_3_valid⟩,leaf_adv350B0Span2_45_4_valid⟩,leaf_adv350B0Span2_45_5_valid⟩,leaf_adv350B0Span2_45_6_valid⟩,leaf_adv350B0Span2_45_7_valid⟩,leaf_adv350B0Span2_45_8_valid⟩

theorem middlePrimal_replay_adv350B0Span2_45 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_45.orders model_adv350B0Span2_45.signs := by
    simpa only [model_adv350B0Span2_45,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_45.orders model_adv350B0Span2_45.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_45.orders model_adv350B0Span2_45.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_45.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_44_12_valid
    · exact cap_adv350B0Span2_44_3_valid
    · exact cap_adv350B0Span2_44_1_valid
    · exact cap_adv350B0Span2_44_4_valid
    · exact cap_adv350B0Span2_44_7_valid
    · exact cap_adv350B0Span2_44_5_valid
    · exact cap_adv350B0Span2_44_0_valid
    · exact cap_adv350B0Span2_44_14_valid
    · exact cap_adv350B0Span2_44_10_valid
    · exact cap_adv350B0Span2_44_8_valid
    · exact cap_adv350B0Span2_45_10_valid
    · exact cap_adv350B0Span2_44_11_valid
    · exact cap_adv350B0Span2_44_9_valid
  have hExtra : model_adv350B0Span2_45.extra.eval (chartPoint p X)≤model_adv350B0Span2_45.extra.bound := by
    simp only [model_adv350B0Span2_45,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_45.signs i (model_adv350B0Span2_45.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_45 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_45,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_45 valid_adv350B0Span2_45
private def model_adv350B0Span2_46 : ChartReplay 64 57 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 226183004213483076590363761207576333139825969021409891685037219041610437765793920623786845611748678204049459033099967790542365703627683408208908260064539727408851582157960445893554100194905644406013092532237481673029842059640122669573496038118401653560062712364726082508750046448516089077717550505256792425675001800179473790330079744745305447119243780293014275629579994623771393931556860709453786850018326791624789776721089732023089232034464756640483115721732699777253363376194278364210292155133137198089224756818958659016496598774205235743176656195124649416548161562144213785640163920435241686645522764577744022906161451304690888423449502617035331172082875587974903571263830297457685342546989207522061957385500282333226932211590947904854188585474659476367903896212322230174663411455362945680471996712820091190335972429424753117803663854222509462115590618388699211555689133447982927991879733526154357580188021893901053139331216163910050041133082631546546988202983297212549859602412159585680380898594899656049370866812597508523955413414327116994480820046004628119539249267891777688489339214120587134137294736613688052951757400255953115562651416344760477201111044580597717878296935200231677026750617188605701862560467513940544319595942075199309876918181101601793157173126925892765998932229073527722556888075574124566368587318939952535599761753504524027462833634842743706152736007043559613025549366743345365124440521483567885441280397713254855111126129456697535335653427891910708 j.val
  caps := ![cap_adv350B0Span2_44_0,cap_adv350B0Span2_44_12,cap_adv350B0Span2_44_10,cap_adv350B0Span2_44_8,cap_adv350B0Span2_44_14,cap_adv350B0Span2_45_10,cap_adv350B0Span2_44_13,cap_adv350B0Span2_44_9]
  extra := asRow 0 0

private def leaf_adv350B0Span2_46_0 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 4027882726516907556527467853407083523969948252442353105028958665238649605769125383985580548047399410702417867437558806015447897937983792036489412671840704837415456889366591402289341151393772364705551617345498850895603445962403310603546938771079424 (-1159795777493776821/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_46_1 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3899762559514023744947168411856778567270542210618045629832703166784739688585058136333703923933676404401506764143691868162578623938159247736635857568544819537550922644853850350091337250725411821655914080723706873151896109195846511650782506966659202 (-561452325196530861/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_46_2 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3953028846746104048495771999753351982840507805172727230969400665360938560331640018810854696464408192852165405555104512184153206891076714244808635246073156138009602830628533194650972336756299491760143809579985012644303070196519762408624577302900865 (-569121107820758943/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_46_3 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3909680840278962502169343628945563190988002553980661384287648117709729109617496923081792126791764259311453765078496182377032329910080399834557514488181164974211609187577291159050413790646537518756626905596139196990212967930387183140614050130522241 (-1157657967531300837/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_46_4 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3007679696011917920991776086298716574353180371750579825996663675900432465864278907782979239128880870607806334661437110262308041819804283927933576401286684778439951129529275885221629558827272376159286066072082373886896848827423393008716002370564225 (-284934235861749820239/62500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_46_5 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 4006656092353226715559188360985375730745792872655578723034869919774984009294210125102806381807074659291295174861742443862036747860582621194359986464286094774106627999421602877672754069192473738966448319760662172285040044904484494870005252896764032 (-144210467202786509277/31250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_46_6 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3607011408293298237074052033719858784897688731338461674553830451713896433069203652341115350904598280965969789621608376348253671507752458719176562246399991597925274303824729128455159697029115269430919928440768368332634259120445296116412645626708227 (-1149156344735406695469/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_46_7 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 2530515332942328847708112094401690904069050858675885024941745361599925377885644277313415048026571529820065335719953019997913296156996467748019908274661061949063571643406062081221191857895383223951170782238153245689290082353335264181089576540012806 (-2319597464097453910821/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_46_8 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 2045878678292756855126903301841587947980816630852930755154974049054584621608755315325543629644480760059039445848802629731854942878378812807708366624760286176987726492822177101308931382921196706776872638674499022169238511442775891079559527920783622 (-2316223604959603252287/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_46_9 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3911951898272779245714302510234442633185834368899710465960062709722693905598703900877043409853375070079689960177166542069630231859013928370336583762377557453972384881994189318577605837954398691566959065986996362968358460167004463281065498066571393 (-2252828914249783413/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_46_10 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 3427199256637779371835674533030895428498190024647372424628894401375614965538822111186562679830617791951759843379599984386750020725806940825890194898963139873612764461588959160028543153573328528430139701921787915478266250765613077147013438235725955 (-2187783254529018491643/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_46_11 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 2382240701612095948778905985892887152699201149477360510120548750515891896325327833879185511031326947070498828268935562848056907869907111489988725808646858534640494464531828129764570062185250517068706992473404581971794820483620079310853294492872966 (-2236557030057533099319/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_46_12 : ReplayLeaf 57 8 := (decodeReplayLeaf 16 1934758796415020686445693581072255849165730187097832979087280552838659005007968012879795382285801383343005365325765598275315532144247851429261586831118008581110808229093835393670644908305923416757425246694838342103476759507809185670266837395005702 (-1118826354944633602191/250000000000000000000:ℚ) true)

private def tree_adv350B0Span2_46 : ChartTree 57 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.leaf leaf_adv350B0Span2_46_0)
            (.leaf leaf_adv350B0Span2_46_1))
          (.leaf leaf_adv350B0Span2_46_2))
        (.split 2 false
          (.leaf leaf_adv350B0Span2_46_3)
          (.leaf leaf_adv350B0Span2_46_4)))
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350B0Span2_46_5)
          (.leaf leaf_adv350B0Span2_46_6))
        (.split 2 false
          (.leaf leaf_adv350B0Span2_46_7)
          (.leaf leaf_adv350B0Span2_46_8))))
    (.split 0 false
      (.leaf leaf_adv350B0Span2_46_9)
      (.split 0 true
        (.leaf leaf_adv350B0Span2_46_10)
        (.split 2 false
          (.leaf leaf_adv350B0Span2_46_11)
          (.leaf leaf_adv350B0Span2_46_12))))

private theorem support_adv350B0Span2_46 : ∀ j, ((model_adv350B0Span2_46.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_46_0_valid : leaf_adv350B0Span2_46_0.Valid model_adv350B0Span2_46 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_adv350B0Span2_46_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_46_1_valid : leaf_adv350B0Span2_46_1.Valid model_adv350B0Span2_46 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B0Span2_46_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_46_2_valid : leaf_adv350B0Span2_46_2.Valid model_adv350B0Span2_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv350B0Span2_46_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_46_3_valid : leaf_adv350B0Span2_46_3.Valid model_adv350B0Span2_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_adv350B0Span2_46_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_46_4_valid : leaf_adv350B0Span2_46_4.Valid model_adv350B0Span2_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_adv350B0Span2_46_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_46_5_valid : leaf_adv350B0Span2_46_5.Valid model_adv350B0Span2_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_adv350B0Span2_46_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_46_6_valid : leaf_adv350B0Span2_46_6.Valid model_adv350B0Span2_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_adv350B0Span2_46_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_46_7_valid : leaf_adv350B0Span2_46_7.Valid model_adv350B0Span2_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B0Span2_46_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_46_8_valid : leaf_adv350B0Span2_46_8.Valid model_adv350B0Span2_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B0Span2_46_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_46_9_valid : leaf_adv350B0Span2_46_9.Valid model_adv350B0Span2_46 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) leaf_adv350B0Span2_46_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_46_10_valid : leaf_adv350B0Span2_46_10.Valid model_adv350B0Span2_46 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B0Span2_46_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_46_11_valid : leaf_adv350B0Span2_46_11.Valid model_adv350B0Span2_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B0Span2_46_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_46_12_valid : leaf_adv350B0Span2_46_12.Valid model_adv350B0Span2_46 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B0Span2_46_12 (by decide +kernel)

private theorem valid_adv350B0Span2_46 : tree_adv350B0Span2_46.Valid model_adv350B0Span2_46 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B0Span2_46_0_valid,leaf_adv350B0Span2_46_1_valid⟩,leaf_adv350B0Span2_46_2_valid⟩,⟨leaf_adv350B0Span2_46_3_valid,leaf_adv350B0Span2_46_4_valid⟩⟩,⟨⟨leaf_adv350B0Span2_46_5_valid,leaf_adv350B0Span2_46_6_valid⟩,⟨leaf_adv350B0Span2_46_7_valid,leaf_adv350B0Span2_46_8_valid⟩⟩⟩,⟨leaf_adv350B0Span2_46_9_valid,⟨leaf_adv350B0Span2_46_10_valid,⟨leaf_adv350B0Span2_46_11_valid,leaf_adv350B0Span2_46_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_46 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_46.orders model_adv350B0Span2_46.signs := by
    simpa only [model_adv350B0Span2_46,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_46.orders model_adv350B0Span2_46.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_46.orders model_adv350B0Span2_46.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_46.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_44_0_valid
    · exact cap_adv350B0Span2_44_12_valid
    · exact cap_adv350B0Span2_44_10_valid
    · exact cap_adv350B0Span2_44_8_valid
    · exact cap_adv350B0Span2_44_14_valid
    · exact cap_adv350B0Span2_45_10_valid
    · exact cap_adv350B0Span2_44_13_valid
    · exact cap_adv350B0Span2_44_9_valid
  have hExtra : model_adv350B0Span2_46.extra.eval (chartPoint p X)≤model_adv350B0Span2_46.extra.bound := by
    simp only [model_adv350B0Span2_46,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_46.signs i (model_adv350B0Span2_46.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_46 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_46,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_46 valid_adv350B0Span2_46
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,false,true],![true,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_44 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_45 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_46 p ha hb X h

#print axioms solution
