-- Prove2me | solution 1 for Hlawka350.advB0Span2p21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:52:45.402508+00:00
-- url     : https://prove2.me/submissions/b8834fc8-c1d8-4e6a-8119-e998ea46e642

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
private def cap_adv350B0Span2_62_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(890377/100000000:ℚ),(890377/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_0_valid : cap_adv350B0Span2_62_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9799572685057/10000000000000:ℚ),(890747/10000000:ℚ),(44273/5000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_1_valid : cap_adv350B0Span2_62_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_1) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(4872883/100000000:ℚ),(890747/10000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_2_valid : cap_adv350B0Span2_62_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_3_valid : cap_adv350B0Span2_62_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(890377/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_4_valid : cap_adv350B0Span2_62_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9799572685057/10000000000000:ℚ),(44273/5000000:ℚ),(890747/10000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_5_valid : cap_adv350B0Span2_62_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(890377/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_6_valid : cap_adv350B0Span2_62_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(890747/10000000:ℚ),(4872883/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_7_valid : cap_adv350B0Span2_62_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_7) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_8_valid : cap_adv350B0Span2_62_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_8) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_9_valid : cap_adv350B0Span2_62_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_9) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_10_valid : cap_adv350B0Span2_62_10.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_10) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_11_valid : cap_adv350B0Span2_62_11.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_11) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_12_valid : cap_adv350B0Span2_62_12.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_12) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_13 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_13_valid : cap_adv350B0Span2_62_13.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_13) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_62_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_62_14_valid : cap_adv350B0Span2_62_14.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_62_14) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_62 : ChartReplay 64 75 15 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 1521014793833013878642785707078563238018738675225371192780481265806729765422918366412893030410805662302937334914707307363622207086934235009424969904705266778598658835748350812519670139759056399371245286405422581449619363609513801453034644746711137187381848456114438841105357436578013048393518939300912521389408660619420935601221104656248318640998778940525046702936206644795113698005689058713644945711238233938415153612085949422281686690806494480093592527412323793102155293690442279566718095397649291220943802481884691646766229114335618556279099268907515921304679312720850173837919906674096247685205555353348466242299310290148654480332196980462885867989440367065970239682247844791526203356410089947130153683696522026678160372250818272271518036245763937572356942529414568845727930948051720676235721259346142032808988573964936259072526780456473181291172386419003623072419799372578509792585601902566004854323865468352704308040526223559815811587072523293031723967350677852700083354966457169248669018012316552155440350206367781337880905713779460889583893667631959550771386136556911706818678866001494864341071559049192443048579016523755027996814189801850555966887293723353119559256638325610187380416600536525836521143029554588675116986834440598704262278498392141660756690418706990450174401014653349650740874456586243804847280063553026050749738003093824689380902606611902698218750208243572430771156592727361784114785036867285867579195937626742413221418178385103027788465229809615009256568680827462047430945416865522448268869201095220521139477323724559782663161526745045431986555396877643581751048212216420579034614276664479207720056074381321557983011651439303015950753284813106397691406654876885758256641758180104812179622713359432174337206190870408491422859559978359868900243246722187236892775047098460843595297176467148819775359259851683938170152284592328607044479464334004673233235707875566168156642566557090404942727657588330721772690587197197211 j.val
  caps := ![cap_adv350B0Span2_62_0,cap_adv350B0Span2_62_1,cap_adv350B0Span2_62_2,cap_adv350B0Span2_62_3,cap_adv350B0Span2_62_4,cap_adv350B0Span2_62_5,cap_adv350B0Span2_62_6,cap_adv350B0Span2_62_7,cap_adv350B0Span2_62_8,cap_adv350B0Span2_62_9,cap_adv350B0Span2_62_10,cap_adv350B0Span2_62_11,cap_adv350B0Span2_62_12,cap_adv350B0Span2_62_13,cap_adv350B0Span2_62_14]
  extra := asRow 0 0

private def leaf_adv350B0Span2_62_0 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 4026799512781671917619929284129353504149778729451922897351211440785434402000627937260728874717501293547906062691445373695251310047784064762933758587580483870524213872661492977738760581533600839287985413010979908866330611524673103762367069535330434 (-2318967726383667531/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_1 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 3983637220935258124596445683357002208371728054907219010483200465320533087749591030568114429080770673719348807684420944716249737282578183444984275000809050388015937534912162004174831664766144464049627180738138764637306929936303962356940277108678784 (-2294111279812766169/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_2 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 3891667798367958516028153707859450662280991312054750028920088444212721397196818393792941361252504584045342844257579613829024061819548014288101357383145065857041375299271063932615041216781397792780085324977032345922574597429020298578467996916576386 (-2241147600844180881/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_3 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 4006905856378214158356464504426709992167869240078034363839612455596161728172548352093759237631228086754253982590798111244150284133720565401492418426581165561415963170687940421812390815740071911331304709790661422795972019944329041794013316441436290 (-1153755655873551393/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_4 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 3985860665138515969763075334096962853891173799560833705674262897083408194510920267866693962742753709647322515399515109966533218406925175531684262431016287996396683595646156954691171990656480806017007363078245404895797900742884756377026287899119746 (-573847937348842527/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_5 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 3899855156355074923044079377584867528765291596285116370613296212364920941694929898530423339045086196095215828353719404868822224848211216342532110751851436101008685891429331849387797052057607197831321425863357220140814372684105723187183833064296578 (-1122931305632887671/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_6 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 4005873017408265205921496496804182891490863965544532271947421825799808338056676958444423080416604184671358302550024426583399768210829927478532222132225256268573977971949482295235208834421223422972886812999455716919453117234845746234304543119323266 (-230691648954683283/50000000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_7 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 3896932586466688061689741958549805577756714268990577921717804934198471540679737239817859958951056021776551633334067463850638825114507238255843213537040311894152666257839623206799298779835580496718524848861373908949514949750998315454520529977262210 (-1122089766538876641/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_8 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 3779170763134381793376563592690725735743843073755195713529118317067288486890785458060041838656989401067206923000478439847978489659118523590791792459227980411859920426391705559385433594714469858940014820327437217558096259072013832889500630938665090 (-544090609965670131/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_9 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 3950536389835570008801337481268212140721372764429895791157724484210287091997441396707552516945958462740321136016805155183953879947039095943603759008081879266568588348667858636074130638018848983466338922916648925307887565112712663799269743406174338 (-568762264892575269/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_10 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 3911348390872741244078251744167638008162702967842300685222155540598963385193786936561724046630192695997060751612960215534563453892441725147628790696017232805517373785738634909375913947244530664844187350027301459178092311854824528140718372629385346 (-1126240661249789001/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_11 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 3863852462677446386623435397333618722470289474857478216773415788746888781983804756518202649875920130471034960448309990671488986780138753844563254311753829375290794574019129181637514848847715943388886159241450707700813205574664503601868304142987394 (-178010340190443/40000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_12 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 3976730903127196781408355241016185535659210560889801178479109143802788530020456707890828751346478571026849160781283885308529628397756768883399785953495149891167651887089452775765088059543856441277096006368442709851324480497864899257409744713257090 (-286266756586396527/62500000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_13 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 3917203089873328946448121785727786595879416788179450516666181288730142747551203603988426042104382310136912873103215483968766632012705372221538085756271606563845328348989181501329882404304493737938985732127763756263162610914745722668941530012274818 (-281981619335554353/62500000000000000:ℚ) true)
private def leaf_adv350B0Span2_62_14 : ReplayLeaf 75 15 := (decodeReplayLeaf 16 3757077365235221046018784719021005680546956282717515043947544785293390263386054804442846198490006600890688828994974300574278748847051340745619757444870621575014714714588818901783709775832101995141733932485551888478221789380691193314135230575841410 (-135227449517097897/31250000000000000:ℚ) true)

private def tree_adv350B0Span2_62 : ChartTree 75 15 :=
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
                          (.leaf leaf_adv350B0Span2_62_0)
                          (.leaf leaf_adv350B0Span2_62_1))
                        (.leaf leaf_adv350B0Span2_62_2))
                      (.leaf leaf_adv350B0Span2_62_3))
                    (.leaf leaf_adv350B0Span2_62_4))
                  (.leaf leaf_adv350B0Span2_62_5))
                (.leaf leaf_adv350B0Span2_62_6))
              (.leaf leaf_adv350B0Span2_62_7))
            (.leaf leaf_adv350B0Span2_62_8))
          (.leaf leaf_adv350B0Span2_62_9))
        (.leaf leaf_adv350B0Span2_62_10))
      (.leaf leaf_adv350B0Span2_62_11))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv350B0Span2_62_12)
        (.leaf leaf_adv350B0Span2_62_13))
      (.leaf leaf_adv350B0Span2_62_14))

private theorem support_adv350B0Span2_62 : ∀ j, ((model_adv350B0Span2_62.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_62_0_valid : leaf_adv350B0Span2_62_0.Valid model_adv350B0Span2_62 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv350B0Span2_62_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_1_valid : leaf_adv350B0Span2_62_1.Valid model_adv350B0Span2_62 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B0Span2_62_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_2_valid : leaf_adv350B0Span2_62_2.Valid model_adv350B0Span2_62 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B0Span2_62_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_3_valid : leaf_adv350B0Span2_62_3.Valid model_adv350B0Span2_62 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_62_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_4_valid : leaf_adv350B0Span2_62_4.Valid model_adv350B0Span2_62 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B0Span2_62_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_5_valid : leaf_adv350B0Span2_62_5.Valid model_adv350B0Span2_62 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B0Span2_62_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_6_valid : leaf_adv350B0Span2_62_6.Valid model_adv350B0Span2_62 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B0Span2_62_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_7_valid : leaf_adv350B0Span2_62_7.Valid model_adv350B0Span2_62 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B0Span2_62_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_8_valid : leaf_adv350B0Span2_62_8.Valid model_adv350B0Span2_62 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B0Span2_62_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_9_valid : leaf_adv350B0Span2_62_9.Valid model_adv350B0Span2_62 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_62_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_10_valid : leaf_adv350B0Span2_62_10.Valid model_adv350B0Span2_62 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B0Span2_62_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_11_valid : leaf_adv350B0Span2_62_11.Valid model_adv350B0Span2_62 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv350B0Span2_62_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_12_valid : leaf_adv350B0Span2_62_12.Valid model_adv350B0Span2_62 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) leaf_adv350B0Span2_62_12 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_13_valid : leaf_adv350B0Span2_62_13.Valid model_adv350B0Span2_62 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_62_13 (by decide +kernel)
private theorem leaf_adv350B0Span2_62_14_valid : leaf_adv350B0Span2_62_14.Valid model_adv350B0Span2_62 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_62) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) leaf_adv350B0Span2_62_14 (by decide +kernel)

private theorem valid_adv350B0Span2_62 : tree_adv350B0Span2_62.Valid model_adv350B0Span2_62 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_62_0_valid,leaf_adv350B0Span2_62_1_valid⟩,leaf_adv350B0Span2_62_2_valid⟩,leaf_adv350B0Span2_62_3_valid⟩,leaf_adv350B0Span2_62_4_valid⟩,leaf_adv350B0Span2_62_5_valid⟩,leaf_adv350B0Span2_62_6_valid⟩,leaf_adv350B0Span2_62_7_valid⟩,leaf_adv350B0Span2_62_8_valid⟩,leaf_adv350B0Span2_62_9_valid⟩,leaf_adv350B0Span2_62_10_valid⟩,leaf_adv350B0Span2_62_11_valid⟩,⟨⟨leaf_adv350B0Span2_62_12_valid,leaf_adv350B0Span2_62_13_valid⟩,leaf_adv350B0Span2_62_14_valid⟩⟩

theorem middlePrimal_replay_adv350B0Span2_62 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_62.orders model_adv350B0Span2_62.signs := by
    simpa only [model_adv350B0Span2_62,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_62.orders model_adv350B0Span2_62.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_62.orders model_adv350B0Span2_62.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_62.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_62_0_valid
    · exact cap_adv350B0Span2_62_1_valid
    · exact cap_adv350B0Span2_62_2_valid
    · exact cap_adv350B0Span2_62_3_valid
    · exact cap_adv350B0Span2_62_4_valid
    · exact cap_adv350B0Span2_62_5_valid
    · exact cap_adv350B0Span2_62_6_valid
    · exact cap_adv350B0Span2_62_7_valid
    · exact cap_adv350B0Span2_62_8_valid
    · exact cap_adv350B0Span2_62_9_valid
    · exact cap_adv350B0Span2_62_10_valid
    · exact cap_adv350B0Span2_62_11_valid
    · exact cap_adv350B0Span2_62_12_valid
    · exact cap_adv350B0Span2_62_13_valid
    · exact cap_adv350B0Span2_62_14_valid
  have hExtra : model_adv350B0Span2_62.extra.eval (chartPoint p X)≤model_adv350B0Span2_62.extra.bound := by
    simp only [model_adv350B0Span2_62,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_62.signs i (model_adv350B0Span2_62.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_62 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_62,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_62 valid_adv350B0Span2_62
private def model_adv350B0Span2_63 : ChartReplay 64 32 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 378440221937143066894022404200448506609656322732623899790364582052034363007906536820728870119833017180877307918025006372149934598551680528027558639125702301950166576213781575166017835369715781794846371143759592312825696324460338262208738705638837380571656519206286781893509297446176607691437764563916248062949027511029990552132758780076419426409193642197065872390876101994596781477160351077056281163516738151411099211199288290907824071032865350272100822153719346971316148954844441535820770702635242244532860672756502914175205793418998860462038300282501330687398726449603819568457107700431555575727609823759049766855365814934645198949108199742515830471211195807176009366459440176906038344898143628080542601281091817427701830785327022078063677139381899533418655880113601755519409743112561064754278197869032514936759931933496277374 j.val
  caps := ![cap_adv350B0Span2_62_3,cap_adv350B0Span2_62_8,cap_adv350B0Span2_62_11,cap_adv350B0Span2_62_9,cap_adv350B0Span2_62_10]
  extra := asRow 0 0

private def leaf_adv350B0Span2_63_0 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 4028080422726069631265360477325479529927240808844070716791250168331084562452599370878885932482198120373047931054910186340226503688482327205978155804360458943427108081449947935885449409106614077269444376449772520645464870779390862443391626039308418 (-1159852717102904529/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_63_1 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3863816127208172671530794626112860059689389015877459994984583473888177911654741765100615161066787845620096809345186105871246960726232479026845990616307829091077938245837818444865719658860234827301605643619825163916071270587558789559586090351501442 (-1112554152907348479/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_63_2 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3909774765513513076783320469263412240900158410055748170627730521913138591006396296256759280736190851439259919145206685811924563712981045633146980364873375520046771977317084924287662970665548549942021603445411889215985238191841013998508491701891200 (-562893781755016828833/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_63_3 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3922235278874848915623468196871819449009950556495068254875551639696721806871994637389746227248869573608245784884101554727307910374833994137550316292784644888091154602996907294177077395908889378707762266418896932078266716855339521796194601158434946 (-2258750929704849687/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_63_4 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3824829184508653605896560883610575152241587715730160932823782364231091437611801279868857412521865058213555518963925152587104606400691997443798856705735567968869583202667123424174374363254755544139583982720375594852190028864279157359037778885464194 (-275332043151513081/62500000000000000:ℚ) true)
private def leaf_adv350B0Span2_63_5 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3796852670406770776611915641628745146295955011112018717420656299185154218059158636467641799269758560958765990028984019470840420875589060524618601674601712611046519581710891061656510241109976351511174841713885446460047324295948320772259147030200450 (-1093272588050050701/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_63_6 : ReplayLeaf 32 5 := (decodeReplayLeaf 16 3775471343517634207633744786959131426600245564602524272153261188642308075076508640990823145993347494698858979805377400317099038774901512871194572821539347937694634878551173680833225046331430825420286354796689935895828015812871411019193745467826436 (-543557999247267111279/125000000000000000000:ℚ) true)

private def tree_adv350B0Span2_63 : ChartTree 32 5 :=
  .split 2 true
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.split 2 false
              (.leaf leaf_adv350B0Span2_63_0)
              (.leaf leaf_adv350B0Span2_63_1))
            (.leaf leaf_adv350B0Span2_63_2))
          (.leaf leaf_adv350B0Span2_63_3))
        (.leaf leaf_adv350B0Span2_63_4))
      (.leaf leaf_adv350B0Span2_63_5))
    (.leaf leaf_adv350B0Span2_63_6)

private theorem support_adv350B0Span2_63 : ∀ j, ((model_adv350B0Span2_63.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_63_0_valid : leaf_adv350B0Span2_63_0.Valid model_adv350B0Span2_63 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_63) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_adv350B0Span2_63_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_63_1_valid : leaf_adv350B0Span2_63_1.Valid model_adv350B0Span2_63 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_63) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_adv350B0Span2_63_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_63_2_valid : leaf_adv350B0Span2_63_2.Valid model_adv350B0Span2_63 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_63) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B0Span2_63_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_63_3_valid : leaf_adv350B0Span2_63_3.Valid model_adv350B0Span2_63 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_63) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B0Span2_63_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_63_4_valid : leaf_adv350B0Span2_63_4.Valid model_adv350B0Span2_63 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_63) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B0Span2_63_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_63_5_valid : leaf_adv350B0Span2_63_5.Valid model_adv350B0Span2_63 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_63) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_63_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_63_6_valid : leaf_adv350B0Span2_63_6.Valid model_adv350B0Span2_63 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_63) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B0Span2_63_6 (by decide +kernel)

private theorem valid_adv350B0Span2_63 : tree_adv350B0Span2_63.Valid model_adv350B0Span2_63 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_63_0_valid,leaf_adv350B0Span2_63_1_valid⟩,leaf_adv350B0Span2_63_2_valid⟩,leaf_adv350B0Span2_63_3_valid⟩,leaf_adv350B0Span2_63_4_valid⟩,leaf_adv350B0Span2_63_5_valid⟩,leaf_adv350B0Span2_63_6_valid⟩

theorem middlePrimal_replay_adv350B0Span2_63 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_63.orders model_adv350B0Span2_63.signs := by
    simpa only [model_adv350B0Span2_63,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_63.orders model_adv350B0Span2_63.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_63.orders model_adv350B0Span2_63.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_63.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_62_3_valid
    · exact cap_adv350B0Span2_62_8_valid
    · exact cap_adv350B0Span2_62_11_valid
    · exact cap_adv350B0Span2_62_9_valid
    · exact cap_adv350B0Span2_62_10_valid
  have hExtra : model_adv350B0Span2_63.extra.eval (chartPoint p X)≤model_adv350B0Span2_63.extra.bound := by
    simp only [model_adv350B0Span2_63,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_63.signs i (model_adv350B0Span2_63.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_63 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_63,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_63 valid_adv350B0Span2_63
private def cap_adv350B0Span2_64_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_64_13_valid : cap_adv350B0Span2_64_13.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_64_13) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_64 : ChartReplay 64 124 15 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 568938393235218585822282834655889131328900194145054297040878417745227734431024412258062723231171906502468174848741515864325194312531647429302365019258222295828709770678644516988774301489618424015684176699690500315727546896418464582895272224337080599868201693231539678730142202389618767561071732494755485476369893534810960712160884765474247213994578353222721971250201225600233807318575751134426179171260817508759883833087171065410697459019343375487413084907912129408046569906602080655778385235429654269631314410928893081350163894230987763584125640335424178376843950171450796003286784064382195686615351506518684024355910014688938272617889525302670245382035865835829118461922889804872524281213533735182526074967337459956845548518340560661669468829743433793181295334784204949770306752366039175919169946354018411733437624510129369144410992062741962668686710004612617379849835122799999471632744325597448063583047361533575633821308977950910991136569458980100916176487385092181760025281107575478095546923318676687897229708655330141783083379259003515201357800822495800714053109696804068212911402763203368716893461025100684915014334932623403265699875779718396974623002017071370070260343786136476460446413641193887243754781298515116800297512554167803031165637139870724614865198995844617789672904604608801896984030555956948466221389785607816666606345535354045729519983168424396516639299507797691411188263617995632322445840069698049062275557871496205492820291281226619651479426442687091191444025954251153012703966647750927843957113793016316818744892214581382615494723599903948651657074293325007608898633705098512369660195453283646064070349699249564677757276874696367299506477330432862691492108820047656939000267728997374584486955056411667318287413888210661362152819170331765463114002776348005334752467656584949514819659792039323829879463254089072911842274548959881380589290454529335400431781225109485659069743520330010255118505210245436952252237080665802762700734889620720763027523695467853624573472554701582690981358003921126222543528544044324981284755191769394702328524089709952079882446103585161196645161018020025254907744994855348913534412937029433503391153502533029667194050145587814102895899975679688559451300122940438909865186668455700919595800476539134445549639582072259475537173987557468390749369177806525896173173177011777245424101031098052229274349278236188096569037603743111927053852636891541489766782959429354221887510700031006993854352511913423321546219254655784345881455650686891002026965144461969417666501588463818197314434135897011318721522306976982132503930405068873261218580161232295612294816256268301074642258329996795601079610920751610114311249810585142222147166823712830732152774507853468776261256682861097830164093787468948988745640639939573591472312594504666232216250134420022722864180538132058910303627130385136971458773632565325919555915987576310753756983602121898503447967286110231036495065011872099193098084196278319476590522963921908370210474268606539899631875145161907023094992296150034771412984201751134263134314991448477339410948297694324923633042176014360589205219396246320532809147285403332839647281323634666250979549731110366535391757321004392590768868561152420704455026592752221811063661 j.val
  caps := ![cap_adv350B0Span2_62_6,cap_adv350B0Span2_62_4,cap_adv350B0Span2_62_0,cap_adv350B0Span2_62_1,cap_adv350B0Span2_62_7,cap_adv350B0Span2_62_3,cap_adv350B0Span2_62_2,cap_adv350B0Span2_62_12,cap_adv350B0Span2_62_8,cap_adv350B0Span2_62_13,cap_adv350B0Span2_62_11,cap_adv350B0Span2_62_9,cap_adv350B0Span2_62_10,cap_adv350B0Span2_64_13,cap_adv350B0Span2_62_14]
  extra := asRow 0 0

private def leaf_adv350B0Span2_64_0 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 4024640482639713153282476039192725288941554645341576504644466539076522418616420303387543672344825228147667542852751979794384969573678309121277654526384205081218268020197673510134082386325903316630746475864009672574475287612872184785757657130696960 (-2317724405125139373/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_1 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3999259571296623044581068936813993501477758037731806031723066633136451058471864833489162447796599469342164662536652825035577051249410409266580964535189733818584386221353284804650886422189606655117532328900850830205117774194699264675251611101135104 (-18424863419412759/4000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_2 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3979202157835588875268786829531387999615226163218512602254939036549943707351963142144229440432366626436772975529469548239183442041979265960294268489042330479448416623857747988575655935532227508810902234043069433850008924461781433051884552301998208 (-1145778617226681471/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_3 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3914792290092666664966996579629675062412665069694147539151791980762844637779395242456396185772423600137862061842710156152962348716472478852751748524251859686822215088078600323825347260598779030151546336752179681755968530449452813726084914836766981 (-563616159902167347/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_4 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3967684569437083629779353053170189326742593916733062203827271715683244079710681025958044676891385844195433002752169616541880477321301383076612048483924750669363137417638222411815301318112770756301634966473299261928780018925610892525717533274243333 (-228492447111546447/50000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_5 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3726479227490097991810643858626357273685180656165489680433002238542296975134723401542682009076413429839191482390618538083527079225475175838306046006414423446877249424831096045791235700632786261683700189890034654459890321594254836520918411029610757 (-134126140681983663/31250000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_6 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3910689637931248871041041046870368327981552154696735546391858133320542130003505454896717305393520049802540455403771558021457208656134548207789085617365096389986415227259972498218888811758365725019122291981314055522215288573230810942251012252074245 (-563025490601973339/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_7 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3920159077974673544897961068042009337352599920577235533957146336901913908598659322699406338032185256254573314258541425313570132219376572032561806752467931380315861218088334250348020600529276005893688307367550078412776263746891697025924420987973762 (-564388829792376381/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_8 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3961387437260101090598198892126696023568041407779806000344710686732240844576890640328981646567320205346580848858620030267985126858787294810674761102084285051508738777743225718638336182663624897332346764625478796364808780408113581374563796349190409 (-45625959873414519/10000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_9 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3922268879416326889426432623410430384779712970049232030392938742561240622284774425700624668023604640881257801137627486941762126263390175387714200135829973154558748274552030289925362681149450461608735926236616041687939907958403980249467227075473536 (-564692568345512162511/125000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_10 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3364723738206745214034558128304347885320947755903546086183833675154981959900138935392363390398880671819010472182580040458859345382050681101461658739393907205404348866895073073078422954350572228858831715269607623160383319400475092011097768861778189 (-2300537261842698982479/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_11 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3856778194255856792393841005164344954791716590663893289441203178886419395787053114353847006599898653862159646544484096028206231516739519727071075060150397118856982538783359830582512115989273578701323701632609292342994173213885463692162246435713293 (-2221055291845442464851/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_12 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3998130619149887498532290010627621489672384091908047666206733299238623514072625282225406925754596103002390440387653642620636474891921383675737762578067466083698017016313103265611969866949844515331040874456303470736504833694927782197853817119277317 (-287807225038396701/62500000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_13 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3935856677920790507741802968828662536929775117583808983726015101643617079332886748541987867962481646971937651822010833760260126800354244575725836316064449309323126386374938957245493156534680827507841989619302342891660667174539059853549522606923905 (-566648826761645613/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_14 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3521314816116005532743269561890122340591029023990383265302150680529664708431510561049681458311797388644173049841599502669421862791196362555734777636754914417052730883656687959749719277076960918364416081006578156005204186396772874434450003642646793 (-2318611612726863/500000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_15 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3834643511970460401789441603256223737850320134659437333313934281134859636246412364143628456560986593288026647536877477588343117844115939241471080104792858331857551323825757093884699261727272296774827872037857167378961769820568726430054538374578307 (-1109580579352942233/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_16 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 3834655649840482744674273423934005639335273314507066755478757705380114409759758076276936937655385164155780220072986424119549588126775556468173756973525159207904043670602177918734915395030001422266085784161713235563843779405219806621977710475673729 (-2217309075289048437/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_17 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 4025114484696938300044799687757311715141901795560576236599987350371785957399445243037859089241635027639941573479695579594053781956899131512179351051327874555482284364870076071462050347840688532486352052949520339959357568766439792151490162917372035 (-289749670931270046237/62500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_18 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 2940469731051950108173985710950451735032427886020735643021083564569179703641804844850646491504821189406166929241162315157809319241305349672725569521950312441606207853911077419455314110692827633921092312993133174016521499198949474829153844103532813 (-1157873035369853986383/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_19 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 2606005903903746296585202864147969892873435495408199380355890620599898118003278048709431529982645965104665398402846560983077343075263941949874736530055235148216104946662142558956111086683110939708020222807380856359654564300855578882207775947366669 (-288469400177755910799/62500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_20 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 1767386138247215602678222498994180197168861003493726990768814792300030051832239366572733602732668856743953070105782350211454056494404459856185396576174988154797548903484713510797682096676200773801537871922484344342889407527965332423801528805085453 (-2286787889226363881007/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_64_21 : ReplayLeaf 124 15 := (decodeReplayLeaf 16 2175479092405876554717693902798379921274497838316949545583292145434737128062831741682711456005353483428954105407287286028537609382033460353451962576722239983643328135733295454745469430437393741920114670906962539816060425475312159875120267911069965 (-579866059788818701791/125000000000000000000:ℚ) true)

private def tree_adv350B0Span2_64 : ChartTree 124 15 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 1 true
                (.split 2 true
                  (.split 0 false
                    (.split 2 false
                      (.leaf leaf_adv350B0Span2_64_0)
                      (.leaf leaf_adv350B0Span2_64_1))
                    (.leaf leaf_adv350B0Span2_64_2))
                  (.leaf leaf_adv350B0Span2_64_3))
                (.leaf leaf_adv350B0Span2_64_4))
              (.leaf leaf_adv350B0Span2_64_5))
            (.leaf leaf_adv350B0Span2_64_6))
          (.leaf leaf_adv350B0Span2_64_7))
        (.leaf leaf_adv350B0Span2_64_8))
      (.split 0 true
        (.leaf leaf_adv350B0Span2_64_9)
        (.split 2 true
          (.leaf leaf_adv350B0Span2_64_10)
          (.leaf leaf_adv350B0Span2_64_11))))
    (.split 0 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.leaf leaf_adv350B0Span2_64_12)
            (.leaf leaf_adv350B0Span2_64_13))
          (.leaf leaf_adv350B0Span2_64_14))
        (.split 0 true
          (.leaf leaf_adv350B0Span2_64_15)
          (.leaf leaf_adv350B0Span2_64_16)))
      (.split 0 true
        (.leaf leaf_adv350B0Span2_64_17)
        (.split 2 true
          (.split 1 true
            (.split 1 false
              (.leaf leaf_adv350B0Span2_64_18)
              (.leaf leaf_adv350B0Span2_64_19))
            (.leaf leaf_adv350B0Span2_64_20))
          (.leaf leaf_adv350B0Span2_64_21))))

private theorem support_adv350B0Span2_64 : ∀ j, ((model_adv350B0Span2_64.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_64_0_valid : leaf_adv350B0Span2_64_0.Valid model_adv350B0Span2_64 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv350B0Span2_64_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_1_valid : leaf_adv350B0Span2_64_1.Valid model_adv350B0Span2_64 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B0Span2_64_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_2_valid : leaf_adv350B0Span2_64_2.Valid model_adv350B0Span2_64 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_adv350B0Span2_64_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_3_valid : leaf_adv350B0Span2_64_3.Valid model_adv350B0Span2_64 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true) leaf_adv350B0Span2_64_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_4_valid : leaf_adv350B0Span2_64_4.Valid model_adv350B0Span2_64 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_64_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_5_valid : leaf_adv350B0Span2_64_5.Valid model_adv350B0Span2_64 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv350B0Span2_64_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_6_valid : leaf_adv350B0Span2_64_6.Valid model_adv350B0Span2_64 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B0Span2_64_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_7_valid : leaf_adv350B0Span2_64_7.Valid model_adv350B0Span2_64 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B0Span2_64_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_8_valid : leaf_adv350B0Span2_64_8.Valid model_adv350B0Span2_64 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B0Span2_64_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_9_valid : leaf_adv350B0Span2_64_9.Valid model_adv350B0Span2_64 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv350B0Span2_64_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_10_valid : leaf_adv350B0Span2_64_10.Valid model_adv350B0Span2_64 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv350B0Span2_64_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_11_valid : leaf_adv350B0Span2_64_11.Valid model_adv350B0Span2_64 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv350B0Span2_64_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_12_valid : leaf_adv350B0Span2_64_12.Valid model_adv350B0Span2_64 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_adv350B0Span2_64_12 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_13_valid : leaf_adv350B0Span2_64_13.Valid model_adv350B0Span2_64 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B0Span2_64_13 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_14_valid : leaf_adv350B0Span2_64_14.Valid model_adv350B0Span2_64 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_64_14 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_15_valid : leaf_adv350B0Span2_64_15.Valid model_adv350B0Span2_64 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_adv350B0Span2_64_15 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_16_valid : leaf_adv350B0Span2_64_16.Valid model_adv350B0Span2_64 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv350B0Span2_64_16 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_17_valid : leaf_adv350B0Span2_64_17.Valid model_adv350B0Span2_64 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv350B0Span2_64_17 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_18_valid : leaf_adv350B0Span2_64_18.Valid model_adv350B0Span2_64 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_adv350B0Span2_64_18 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_19_valid : leaf_adv350B0Span2_64_19.Valid model_adv350B0Span2_64 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_64_19 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_20_valid : leaf_adv350B0Span2_64_20.Valid model_adv350B0Span2_64 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_64_20 (by decide +kernel)
private theorem leaf_adv350B0Span2_64_21_valid : leaf_adv350B0Span2_64_21.Valid model_adv350B0Span2_64 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_64) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv350B0Span2_64_21 (by decide +kernel)

private theorem valid_adv350B0Span2_64 : tree_adv350B0Span2_64.Valid model_adv350B0Span2_64 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_64_0_valid,leaf_adv350B0Span2_64_1_valid⟩,leaf_adv350B0Span2_64_2_valid⟩,leaf_adv350B0Span2_64_3_valid⟩,leaf_adv350B0Span2_64_4_valid⟩,leaf_adv350B0Span2_64_5_valid⟩,leaf_adv350B0Span2_64_6_valid⟩,leaf_adv350B0Span2_64_7_valid⟩,leaf_adv350B0Span2_64_8_valid⟩,⟨leaf_adv350B0Span2_64_9_valid,⟨leaf_adv350B0Span2_64_10_valid,leaf_adv350B0Span2_64_11_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350B0Span2_64_12_valid,leaf_adv350B0Span2_64_13_valid⟩,leaf_adv350B0Span2_64_14_valid⟩,⟨leaf_adv350B0Span2_64_15_valid,leaf_adv350B0Span2_64_16_valid⟩⟩,⟨leaf_adv350B0Span2_64_17_valid,⟨⟨⟨leaf_adv350B0Span2_64_18_valid,leaf_adv350B0Span2_64_19_valid⟩,leaf_adv350B0Span2_64_20_valid⟩,leaf_adv350B0Span2_64_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_64 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_64.orders model_adv350B0Span2_64.signs := by
    simpa only [model_adv350B0Span2_64,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_64.orders model_adv350B0Span2_64.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_64.orders model_adv350B0Span2_64.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_64.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_62_6_valid
    · exact cap_adv350B0Span2_62_4_valid
    · exact cap_adv350B0Span2_62_0_valid
    · exact cap_adv350B0Span2_62_1_valid
    · exact cap_adv350B0Span2_62_7_valid
    · exact cap_adv350B0Span2_62_3_valid
    · exact cap_adv350B0Span2_62_2_valid
    · exact cap_adv350B0Span2_62_12_valid
    · exact cap_adv350B0Span2_62_8_valid
    · exact cap_adv350B0Span2_62_13_valid
    · exact cap_adv350B0Span2_62_11_valid
    · exact cap_adv350B0Span2_62_9_valid
    · exact cap_adv350B0Span2_62_10_valid
    · exact cap_adv350B0Span2_64_13_valid
    · exact cap_adv350B0Span2_62_14_valid
  have hExtra : model_adv350B0Span2_64.extra.eval (chartPoint p X)≤model_adv350B0Span2_64.extra.bound := by
    simp only [model_adv350B0Span2_64,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_64.signs i (model_adv350B0Span2_64.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_64 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_64,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_64 valid_adv350B0Span2_64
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
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![true,false,true],![true,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_62 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_63 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_64 p ha hb X h

#print axioms solution
