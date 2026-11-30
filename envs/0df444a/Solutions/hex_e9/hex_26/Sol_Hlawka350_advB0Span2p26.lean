-- Prove2me | solution 1 for Hlawka350.advB0Span2p26
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:53:55.484121+00:00
-- url     : https://prove2.me/submissions/48dae62a-d282-4aa6-9b19-9c19c6bcb33f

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
private def cap_adv350B0Span2_75_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_0_valid : cap_adv350B0Span2_75_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(890377/100000000:ℚ),(890377/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_1_valid : cap_adv350B0Span2_75_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9799572685057/10000000000000:ℚ),(44273/5000000:ℚ),(890747/10000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_2_valid : cap_adv350B0Span2_75_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9799572685057/10000000000000:ℚ),(890747/10000000:ℚ),(44273/5000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_3_valid : cap_adv350B0Span2_75_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_3) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(890377/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_4_valid : cap_adv350B0Span2_75_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(890377/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_5_valid : cap_adv350B0Span2_75_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(890747/10000000:ℚ),(4872883/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_6_valid : cap_adv350B0Span2_75_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_6) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(4872883/100000000:ℚ),(890747/10000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_7_valid : cap_adv350B0Span2_75_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(78125000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_8_valid : cap_adv350B0Span2_75_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_8) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_9_valid : cap_adv350B0Span2_75_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_9) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_10_valid : cap_adv350B0Span2_75_10.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_10) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_11_valid : cap_adv350B0Span2_75_11.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_11) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_12_valid : cap_adv350B0Span2_75_12.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_12) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_75_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_75_13_valid : cap_adv350B0Span2_75_13.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_75_13) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_75 : ChartReplay 64 132 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 1019337768289908586064545689316522365003690477896742849541382423261237693934561171099814087474119109284726260906292581619507802046148717266071135388734888513608627118511262211002996421728337925814315557273826720082488602562153552008114799253602069821025720259877147392965928261456678329611581633762611163530890336697124790860467056604069458198174992723681252088437193195650474729456026538994342025960981581451296371902816336968432013101720617544209014958240057231560270216769968526216307807093525182832047266842228676459819652469583717311050119191885500889334597996055699866771158792586918520859547100587657032922634012591455401810832778779913799902772700341497238558525233073723909809174072702848401575023490284161360125811537928641900104828869175358383165359940135476003474089550142470539786543082912123494425602788930037698468310401767603154432439749056422504297228474395468445651636531995316115040119769718333964944433736460557350344924266895585342053768116437948291776365599022257563489078798370518810566501019552710168776524376873194659699781610360073375566591885068875948032229893327502187438460494960912509291348368957878211847310562342288780576499526669549971591424752815154114157481584417060044804693529730168577084196104241732058854218648493948081594613541144428584360683538195169353579677580701244236454436770651322909919179018078837163542083437706830643834868924486560965382525410986383539781996598077737135201689041944072292878400153974643066301661808581593532269491515345990658248784381149939614060949050517651563747812353143835587780332826889196668516564947061707522175455664338804560716677232056442650381204853277280293693592094308695334281561679709700519416665420703417110017271746846501718311368620974951596229628519993347819544585179318531777409876365957474190834316690941937916640279219474580061427947203073781637243144140886077928923693170965279620088781047024129484755492155894114602142616773700749892338073164388467868122620490531547219239880615427923008735910022636732235334374048706564930738835002866273868431130868128514594844725748811178149121167961158642159973411158918703390630983590673118721872239397465063144672104071324319627208984552755097051463953000091127674245473672670710808592147297720070813847206821044887484597862797057659442567992665455981841845653635901206013568156540399158068746719111571903934616477788332021131635841951619217561616009922054045115930650462755173305242525791973053993527814971666424565219160702524304080081453649274548983905334676806985565904124532805621541878248163890053098245457188677144681795423079508245307320598577220228026345978623642007025191160671970654738493233177809446375202167193946347710180596984781342479229580317133188928675941094308950479433332043392464487343498190459521036662299436584529275934379087970808347804007455660355293412690659645349705339546253574590788780729290748441023300764924501557753427200377845437725502714094303699428715444132466937207570506431364549426996523761453791095629559001930254865907323346669623811283270779189269924586448460094803885683425033762680574428077156543456460713993925104609526194455929062339834497650572245080385503683181467794155641648348675367747843489381749406643368309064559582811558890985738076107853324227842515603250390675991896704102248366741206379973550446016370112110289486202189235486909742648126663016221948134817104873857916475015523999020533022527050686600875091443086046674528277337767 j.val
  caps := ![cap_adv350B0Span2_75_0,cap_adv350B0Span2_75_1,cap_adv350B0Span2_75_2,cap_adv350B0Span2_75_3,cap_adv350B0Span2_75_4,cap_adv350B0Span2_75_5,cap_adv350B0Span2_75_6,cap_adv350B0Span2_75_7,cap_adv350B0Span2_75_8,cap_adv350B0Span2_75_9,cap_adv350B0Span2_75_10,cap_adv350B0Span2_75_11,cap_adv350B0Span2_75_12,cap_adv350B0Span2_75_13]
  extra := asRow 0 0

private def leaf_adv350B0Span2_75_0 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 4028155489982301778280228991723051216288503875014998096329990098779457703216904463376099231989255680321550911536277882955996746593963890191256362685806288816447220153188562284928671828969102163951096877490613768368827881566943182422017684885553280 (-2319748689437852523/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_1 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3975086768724727492011150256559882263268772528948054555814724559279176207515140998011080178299395039548319558443791993692227818644513062460769622302912255968794342652473263038428603801544511705193849181039884340748936991993601680880659157512695936 (-1144593604534196571/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_2 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 4015733239563161156717387474943038249866852279856614876454001295128717096555539609761502121752090058651307902763145056537682642846701203979085451108328580384926237179492876640381660069155432703450704878475769229513558235296901170996554712369320064 (-2312594871833873217/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_3 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 4006263903707461333092292152977212354351540582997941942291388905322273841442973469739839157569737644432793697069071004148406395669293866111101241710838783755746266415638019054166684053418610415870191747266566214700640727119795810794638387982635138 (-1153570802238712917483/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_4 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 4011246603539362650993066029999418249222651137376995806343405706629489126835437990661392358989300700002107181176182912848452544014416425198650119926865933460435266887511926100037471582788224377582938434638644317580669659974703290534240252894158976 (-1155005546189753931/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_5 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3722943330508543986181534456931701645889324296660559531890427326025654558825565373844750585533305122205562571249021172296646731733119666035240619481288685747506864122870969488193140575731458315437584392885921898029378145841930709137329023879528576 (-133998872478291489/31250000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_6 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3320586535765767567835796872404143560776914349195783671129952472242631254171497358633695177950094249709580675689767780498186111882432104252175447663975528071818885196126944781214180258764894781229625721808298147881022872872965658689187464149688450 (-59758477582946463/15625000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_7 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3885255851317460239542390263255894479089119668755484557554949951498642823455358650455598558306196299386018981409919039179369687754811703402859455198603711736063712419468369066030801286807669845404757184243042276412475522640581509459504116887445634 (-1118727546863603913/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_8 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3963446134622389851087527787019968186646375406539791151607901357573451103798496320748071348476479202631636737146009753032237190048865369826366820118910762288954580962840137872324129987784609360498720030818654678710130314529522194540325276332335370 (-1141241800334793574929/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_9 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3988692774034224918984169344209697194498158741142591788011253374775852334916385312430535211867756937460246930110605914178644501010758788375136096430440469170577773184436036607800745557352365036510767965622321025062483881938350964481667793826574466 (-574255668773759781/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_10 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3910471338599366272474657596473700966162908664464307770136374892740289338557188929901493146360872336955847234063648849187663859287823418684984242768119141281472732557520869888120177914092790422865887534883147194618378995040407642156964598049603714 (-1125988113572373771/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_11 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3865504932097956295058387538514613304962143943389919324691893194707849493412500135119565942690385665141997894015621225792977544712910919294714591133820453205001929790857314345782891504024775816867924956312476465319750593992954350123819714102239362 (-2242910252301729513/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_12 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3963488330651223068384703118760005727963644916068280351898609202941222704772263352993671609249540721050069038918717467822718670010150755786212551288193440782327652285203108913207553291977376449206664593163541796477457070409517998296340086601392258 (-1141253946426678963/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_13 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3875877679721585707192314882704598661678528580258692907960586847722985096096492444001399900929739424191228805024005195109109175963279080925371801379008067613057184592115402082366253935489108057018993787424771218346587075056149737931523929794961538 (-558013591298557413/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_14 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3826984411798631516496710450913481089014076142652311374560799252025708594809395235343820351028470480063381926941099027328678565011936147682880443910043976761324776182341589344371178245553993033902360545243122237578321976480059996740724144515346698 (-2244714107446589352561/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_15 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3609231049644574674300975645153028660198156085513239627420992488799217172144240862427570091045117577817530111470315815617131314469472727515800795224015051920218499189839087765937785981938143259157540927257984793018179430210180046802557478590579213 (-2239663290885917661/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_16 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3211239173615265358801845694775900012428625137096788804680598345842678268000168721440468086875597354040796722322433926853719717168012001097136772918307642616263196213731085771808965669653011371929029407167280320346134348757146459766988022031294594 (-1130004492608052600393/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_17 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3176493140188921273109930774504087653806348449256112364798565146410529219530171274271626469499953444201601127935947783318125300746383284115153238858261545569665579169607518017208572233874827236076448786483258390956569784161176993619679319848616202 (-70994963765508325941/15625000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_18 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 3083194907370419334824363444273545655260403881165621426561871498947734869882244181263628623782019575814631455497203501643394007449902054748438714233187180039240875624777849247990649975952517195016956089593536517626490189727018276797716043712954498 (-1153288554990251059239/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_19 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 2923190821901848362909084720849060173856571977448609539174151944883298593817444362066208485096452780756389310420133325465406797818458805300567333731772886473304780665261080801381304243846846765048681066821726675676082461870909980050786342258225282 (-1144618910443766341821/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_20 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 2737094561535036157327680546292391801447491956798035957677651713755694001305553324836249211896832132050700027239966189082529464564125426221242314102478012354262527585047140735171331497896319890184748473901226396010580639459352644706461985059045506 (-86157613263756502497/20000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_75_21 : ReplayLeaf 132 14 := (decodeReplayLeaf 16 2400063653017899342287742788843236704344736298405316673037759856483635673257711591212315144213102141929342410318722091483580838746679657623722770827073024868030055478133948923810221819279024745326858271320842568872285211689255963485439293719151117 (-1158770141078598438981/250000000000000000000:ℚ) true)

private def tree_adv350B0Span2_75 : ChartTree 132 14 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.split 2 true
                      (.leaf leaf_adv350B0Span2_75_0)
                      (.leaf leaf_adv350B0Span2_75_1))
                    (.leaf leaf_adv350B0Span2_75_2))
                  (.leaf leaf_adv350B0Span2_75_3))
                (.leaf leaf_adv350B0Span2_75_4))
              (.leaf leaf_adv350B0Span2_75_5))
            (.leaf leaf_adv350B0Span2_75_6))
          (.leaf leaf_adv350B0Span2_75_7))
        (.leaf leaf_adv350B0Span2_75_8))
      (.split 2 true
        (.leaf leaf_adv350B0Span2_75_9)
        (.split 1 true
          (.leaf leaf_adv350B0Span2_75_10)
          (.leaf leaf_adv350B0Span2_75_11))))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350B0Span2_75_12)
          (.leaf leaf_adv350B0Span2_75_13))
        (.split 2 true
          (.leaf leaf_adv350B0Span2_75_14)
          (.leaf leaf_adv350B0Span2_75_15)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B0Span2_75_16)
          (.leaf leaf_adv350B0Span2_75_17))
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350B0Span2_75_18)
              (.leaf leaf_adv350B0Span2_75_19))
            (.leaf leaf_adv350B0Span2_75_20))
          (.leaf leaf_adv350B0Span2_75_21))))

private def supportIndex_adv350B0Span2_75 {n : ℕ} (start : ℕ) (h : start+n≤132)
    (j : Fin n) : Fin 132 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv350B0Span2_75_through64 : ∀ j : Fin 64, ((model_adv350B0Span2_75.support (supportIndex_adv350B0Span2_75 0 (by decide) j)).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem support_adv350B0Span2_75_through128 : ∀ j : Fin 64, ((model_adv350B0Span2_75.support (supportIndex_adv350B0Span2_75 64 (by decide) j)).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem support_adv350B0Span2_75_through132 : ∀ j : Fin 4, ((model_adv350B0Span2_75.support (supportIndex_adv350B0Span2_75 128 (by decide) j)).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem support_adv350B0Span2_75 : ∀ j, ((model_adv350B0Span2_75.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv350B0Span2_75 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv350B0Span2_75_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv350B0Span2_75 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv350B0Span2_75_through128 a
    rwa [hEq] at hValid
  by_cases ht132 : j.val<132
  · let a : Fin 4 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv350B0Span2_75 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv350B0Span2_75_through132 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv350B0Span2_75_0_valid : leaf_adv350B0Span2_75_0.Valid model_adv350B0Span2_75 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv350B0Span2_75_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_1_valid : leaf_adv350B0Span2_75_1.Valid model_adv350B0Span2_75 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B0Span2_75_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_2_valid : leaf_adv350B0Span2_75_2.Valid model_adv350B0Span2_75 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B0Span2_75_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_3_valid : leaf_adv350B0Span2_75_3.Valid model_adv350B0Span2_75 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv350B0Span2_75_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_4_valid : leaf_adv350B0Span2_75_4.Valid model_adv350B0Span2_75 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B0Span2_75_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_5_valid : leaf_adv350B0Span2_75_5.Valid model_adv350B0Span2_75 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B0Span2_75_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_6_valid : leaf_adv350B0Span2_75_6.Valid model_adv350B0Span2_75 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_adv350B0Span2_75_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_7_valid : leaf_adv350B0Span2_75_7.Valid model_adv350B0Span2_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B0Span2_75_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_8_valid : leaf_adv350B0Span2_75_8.Valid model_adv350B0Span2_75 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B0Span2_75_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_9_valid : leaf_adv350B0Span2_75_9.Valid model_adv350B0Span2_75 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv350B0Span2_75_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_10_valid : leaf_adv350B0Span2_75_10.Valid model_adv350B0Span2_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B0Span2_75_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_11_valid : leaf_adv350B0Span2_75_11.Valid model_adv350B0Span2_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B0Span2_75_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_12_valid : leaf_adv350B0Span2_75_12.Valid model_adv350B0Span2_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350B0Span2_75_12 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_13_valid : leaf_adv350B0Span2_75_13.Valid model_adv350B0Span2_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B0Span2_75_13 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_14_valid : leaf_adv350B0Span2_75_14.Valid model_adv350B0Span2_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350B0Span2_75_14 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_15_valid : leaf_adv350B0Span2_75_15.Valid model_adv350B0Span2_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350B0Span2_75_15 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_16_valid : leaf_adv350B0Span2_75_16.Valid model_adv350B0Span2_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv350B0Span2_75_16 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_17_valid : leaf_adv350B0Span2_75_17.Valid model_adv350B0Span2_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B0Span2_75_17 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_18_valid : leaf_adv350B0Span2_75_18.Valid model_adv350B0Span2_75 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_adv350B0Span2_75_18 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_19_valid : leaf_adv350B0Span2_75_19.Valid model_adv350B0Span2_75 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B0Span2_75_19 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_20_valid : leaf_adv350B0Span2_75_20.Valid model_adv350B0Span2_75 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_adv350B0Span2_75_20 (by decide +kernel)
private theorem leaf_adv350B0Span2_75_21_valid : leaf_adv350B0Span2_75_21.Valid model_adv350B0Span2_75 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B0Span2_75_21 (by decide +kernel)

private theorem valid_adv350B0Span2_75 : tree_adv350B0Span2_75.Valid model_adv350B0Span2_75 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_75_0_valid,leaf_adv350B0Span2_75_1_valid⟩,leaf_adv350B0Span2_75_2_valid⟩,leaf_adv350B0Span2_75_3_valid⟩,leaf_adv350B0Span2_75_4_valid⟩,leaf_adv350B0Span2_75_5_valid⟩,leaf_adv350B0Span2_75_6_valid⟩,leaf_adv350B0Span2_75_7_valid⟩,leaf_adv350B0Span2_75_8_valid⟩,⟨leaf_adv350B0Span2_75_9_valid,⟨leaf_adv350B0Span2_75_10_valid,leaf_adv350B0Span2_75_11_valid⟩⟩⟩,⟨⟨⟨leaf_adv350B0Span2_75_12_valid,leaf_adv350B0Span2_75_13_valid⟩,⟨leaf_adv350B0Span2_75_14_valid,leaf_adv350B0Span2_75_15_valid⟩⟩,⟨⟨leaf_adv350B0Span2_75_16_valid,leaf_adv350B0Span2_75_17_valid⟩,⟨⟨⟨leaf_adv350B0Span2_75_18_valid,leaf_adv350B0Span2_75_19_valid⟩,leaf_adv350B0Span2_75_20_valid⟩,leaf_adv350B0Span2_75_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_75 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_75.orders model_adv350B0Span2_75.signs := by
    simpa only [model_adv350B0Span2_75,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_75.orders model_adv350B0Span2_75.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_75.orders model_adv350B0Span2_75.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_75.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_75_0_valid
    · exact cap_adv350B0Span2_75_1_valid
    · exact cap_adv350B0Span2_75_2_valid
    · exact cap_adv350B0Span2_75_3_valid
    · exact cap_adv350B0Span2_75_4_valid
    · exact cap_adv350B0Span2_75_5_valid
    · exact cap_adv350B0Span2_75_6_valid
    · exact cap_adv350B0Span2_75_7_valid
    · exact cap_adv350B0Span2_75_8_valid
    · exact cap_adv350B0Span2_75_9_valid
    · exact cap_adv350B0Span2_75_10_valid
    · exact cap_adv350B0Span2_75_11_valid
    · exact cap_adv350B0Span2_75_12_valid
    · exact cap_adv350B0Span2_75_13_valid
  have hExtra : model_adv350B0Span2_75.extra.eval (chartPoint p X)≤model_adv350B0Span2_75.extra.bound := by
    simp only [model_adv350B0Span2_75,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_75.signs i (model_adv350B0Span2_75.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_75 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_75,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_75 valid_adv350B0Span2_75
private def model_adv350B0Span2_76 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 2395068591367749046038569209727115516781841141647509336260088101609948464966741369043352531034181939768293272039296826089824655885537563610798124526654360561239854934623427397816875147101259563891155076917541479677147653312112464349973233196351885807892774531697129257874069214023794338801159989401852505323856582265999544307713978694886920105386750331214777884034928778770867604387196365436148488204990932217165015186418155767516102833034642121035391885743739537587 j.val
  caps := ![cap_adv350B0Span2_75_0,cap_adv350B0Span2_75_10,cap_adv350B0Span2_75_8,cap_adv350B0Span2_75_9]
  extra := asRow 0 0

private def leaf_adv350B0Span2_76_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4027908226462726993344427577876260864950983139239093249640486083587210559716043302293580270043749822971876468168162577585104915255752015688527169614108885198923911841213012524915303251917229371352427916247057219944766231238064750539209095831978496 (-2319606265767255101127/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_76_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3878502116433414286757978713001113778467021104959335844886494881216881038739284234831593257797030519982683477508667164864680680737641814658643143697738815368633877293648305494312099415394463236528619562785125682732183784176697417075685547023339648 (-1116782861194914063/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_76_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3845347237951115419398434529391845864355397535741337511922602248435187282821075200817951046809159922367402594467476533464033264881659583624149796440662353439946900939162313146834401496785452671351935046328868481668658383075796945398359215638204544 (-1107236174441805063/250000000000000000:ℚ) true)

private def tree_adv350B0Span2_76 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B0Span2_76_0)
      (.leaf leaf_adv350B0Span2_76_1))
    (.leaf leaf_adv350B0Span2_76_2)

private theorem support_adv350B0Span2_76 : ∀ j, ((model_adv350B0Span2_76.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_76_0_valid : leaf_adv350B0Span2_76_0.Valid model_adv350B0Span2_76 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_76) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B0Span2_76_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_76_1_valid : leaf_adv350B0Span2_76_1.Valid model_adv350B0Span2_76 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_76) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_76_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_76_2_valid : leaf_adv350B0Span2_76_2.Valid model_adv350B0Span2_76 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_76) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B0Span2_76_2 (by decide +kernel)

private theorem valid_adv350B0Span2_76 : tree_adv350B0Span2_76.Valid model_adv350B0Span2_76 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B0Span2_76_0_valid,leaf_adv350B0Span2_76_1_valid⟩,leaf_adv350B0Span2_76_2_valid⟩

theorem middlePrimal_replay_adv350B0Span2_76 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_76.orders model_adv350B0Span2_76.signs := by
    simpa only [model_adv350B0Span2_76,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_76.orders model_adv350B0Span2_76.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_76.orders model_adv350B0Span2_76.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_76.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_75_0_valid
    · exact cap_adv350B0Span2_75_10_valid
    · exact cap_adv350B0Span2_75_8_valid
    · exact cap_adv350B0Span2_75_9_valid
  have hExtra : model_adv350B0Span2_76.extra.eval (chartPoint p X)≤model_adv350B0Span2_76.extra.bound := by
    simp only [model_adv350B0Span2_76,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_76.signs i (model_adv350B0Span2_76.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_76 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_76,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_76 valid_adv350B0Span2_76
private def cap_adv350B0Span2_77_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_77_2_valid : cap_adv350B0Span2_77_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_77_2) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_77 : ChartReplay 64 25 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 32402925244567868126838923771103328651240036076800010473338259925515955209650271312882472650954767945010607554466246648622391371832760250990110099054424687371830355416537352514119660334715385744275109644804810540308494379031299920881704550614543203526203762441156176995314530614079853984359315439308586579389459391276712450505485448577985912520561307786189186947222887372722579786340411912391190723055148722175859683247731678613568695765706656453624131823937133786839856751311325440041411907565997710230870934604935327629129077406332761280438363000612960300237287461547112274491208843631394543426131559821610651156066376133133809953148971820551665 j.val
  caps := ![cap_adv350B0Span2_75_0,cap_adv350B0Span2_75_11,cap_adv350B0Span2_77_2,cap_adv350B0Span2_75_8,cap_adv350B0Span2_75_9]
  extra := asRow 0 0

private def leaf_adv350B0Span2_77_0 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 4027965633899484547471331563134935310833002543523494795414956955160018670076394019459834951964459786552611450592412722409694830083265250095016012457306078100902902172960340002984770714971760457344189680110641520970754545661012206426254901953790208 (-2319639277860720369/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_77_1 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 3744925612198444287504211529147820892331677965410023262221815010043888383506873679968710681290790059234144139462935985455116402849541767735859879586123680860543505711610758034942375413172006473710085110322027050027827584179406700484165053241520258 (-2156641185333700863/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_77_2 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 3840436193227436417534899095338930065658869457337520172383830588934977755016412367183894531370799735824241598392211337571778379593158075130488202006464773610094017675037993543836534518504156525264788553955362846942407714888128011069910438414688384 (-2211644189963042589/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_77_3 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 3729906821330980677403090037802915165671694356462853119297108185741107217457155328114748997492452599548536414865687264802345482225867150467583196706295333499457322136829078251561396532471119287871269579910568521317771784385131692837963010488328324 (-2298990469591018481967/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_77_4 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 3987989637121663842630879015051847132276910906066295696321120306152551538993219711937381323531597069769888470750534686492871610308112926188536728749731979919809685813268294091407349715908066576098920807431675944335396422221294645063837356214354058 (-1148308880607436113/250000000000000000:ℚ) true)

private def tree_adv350B0Span2_77 : ChartTree 25 5 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B0Span2_77_0)
          (.leaf leaf_adv350B0Span2_77_1))
        (.leaf leaf_adv350B0Span2_77_2))
      (.leaf leaf_adv350B0Span2_77_3))
    (.leaf leaf_adv350B0Span2_77_4)

private theorem support_adv350B0Span2_77 : ∀ j, ((model_adv350B0Span2_77.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_77_0_valid : leaf_adv350B0Span2_77_0.Valid model_adv350B0Span2_77 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_77) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B0Span2_77_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_77_1_valid : leaf_adv350B0Span2_77_1.Valid model_adv350B0Span2_77 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_77) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B0Span2_77_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_77_2_valid : leaf_adv350B0Span2_77_2.Valid model_adv350B0Span2_77 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_77) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B0Span2_77_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_77_3_valid : leaf_adv350B0Span2_77_3.Valid model_adv350B0Span2_77 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_77) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B0Span2_77_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_77_4_valid : leaf_adv350B0Span2_77_4.Valid model_adv350B0Span2_77 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_77) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B0Span2_77_4 (by decide +kernel)

private theorem valid_adv350B0Span2_77 : tree_adv350B0Span2_77.Valid model_adv350B0Span2_77 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B0Span2_77_0_valid,leaf_adv350B0Span2_77_1_valid⟩,leaf_adv350B0Span2_77_2_valid⟩,leaf_adv350B0Span2_77_3_valid⟩,leaf_adv350B0Span2_77_4_valid⟩

theorem middlePrimal_replay_adv350B0Span2_77 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_77.orders model_adv350B0Span2_77.signs := by
    simpa only [model_adv350B0Span2_77,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_77.orders model_adv350B0Span2_77.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_77.orders model_adv350B0Span2_77.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_77.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_75_0_valid
    · exact cap_adv350B0Span2_75_11_valid
    · exact cap_adv350B0Span2_77_2_valid
    · exact cap_adv350B0Span2_75_8_valid
    · exact cap_adv350B0Span2_75_9_valid
  have hExtra : model_adv350B0Span2_77.extra.eval (chartPoint p X)≤model_adv350B0Span2_77.extra.bound := by
    simp only [model_adv350B0Span2_77,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_77.signs i (model_adv350B0Span2_77.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_77 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_77,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_77 valid_adv350B0Span2_77

private def model_adv350B0Span2_78 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 54339343176200129643270874468554972605692082271142760603487465811648970014096350369041540871169796361983568944119327536215987431458330606333526917792340056 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B0Span2_78_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 4022406932227080887511740837153650130906547984238131611768030094335876634401852899166682988399862055669954429012049528163375460254209806967146512424609454451960481621266505637589520584434671947611570582956664121251065684518785575092910248054636578 (-463287635752423377/100000000000000000:ℚ) true)

private def tree_adv350B0Span2_78 : ChartTree 6 0 :=
  .leaf leaf_adv350B0Span2_78_0

private theorem support_adv350B0Span2_78 : ∀ j, ((model_adv350B0Span2_78.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_78_0_valid : leaf_adv350B0Span2_78_0.Valid model_adv350B0Span2_78 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_78) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B0Span2_78_0 (by decide +kernel)

private theorem valid_adv350B0Span2_78 : tree_adv350B0Span2_78.Valid model_adv350B0Span2_78 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B0Span2_78_0_valid

theorem middlePrimal_replay_adv350B0Span2_78 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_78.orders model_adv350B0Span2_78.signs := by
    simpa only [model_adv350B0Span2_78,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_78.orders model_adv350B0Span2_78.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_78.orders model_adv350B0Span2_78.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_78.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B0Span2_78.extra.eval (chartPoint p X)≤model_adv350B0Span2_78.extra.bound := by
    simp only [model_adv350B0Span2_78,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_78.signs i (model_adv350B0Span2_78.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_78 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_78,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_78 valid_adv350B0Span2_78

private def model_adv350B0Span2_79 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 43939887506473931991850645524784149284844824030252064497188918318156191850812589739459207110708055122809323225122657758916201881131757162021600946477537368 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B0Span2_79_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 4025397849263404537905791388400488814274706535998100945587618858808729710679405081162690618671940146391783646181269045452020664250446297034983444873619398754639858669988297653285677135885998468517833860593722242679217484624240127957124913294577698 (-2318160571806059613/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_79 : ChartTree 6 0 :=
  .leaf leaf_adv350B0Span2_79_0

private theorem support_adv350B0Span2_79 : ∀ j, ((model_adv350B0Span2_79.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_79_0_valid : leaf_adv350B0Span2_79_0.Valid model_adv350B0Span2_79 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_79) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B0Span2_79_0 (by decide +kernel)

private theorem valid_adv350B0Span2_79 : tree_adv350B0Span2_79.Valid model_adv350B0Span2_79 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B0Span2_79_0_valid

theorem middlePrimal_replay_adv350B0Span2_79 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_79.orders model_adv350B0Span2_79.signs := by
    simpa only [model_adv350B0Span2_79,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_79.orders model_adv350B0Span2_79.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_79.orders model_adv350B0Span2_79.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_79.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B0Span2_79.extra.eval (chartPoint p X)≤model_adv350B0Span2_79.extra.bound := by
    simp only [model_adv350B0Span2_79,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_79.signs i (model_adv350B0Span2_79.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_79 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_79,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_79 valid_adv350B0Span2_79
private def cap_adv350B0Span2_80_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_80_4_valid : cap_adv350B0Span2_80_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_80_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_80 : ChartReplay 64 29 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 691912736933280656894618387808426208163403447598874555102524950751220502635311105548642507394695494952487575789096498739647874878839323411413371705331104150547136943996398657127402800843074507965102338711348416540717170387623419622444918270178060178554651378229106088597763823876812983066196178160146087953295830477554897192859865916690232536655601657931279127157546503120329104436921261657381427671103149974117212878278380318398782652824625064298108766054701455762394776322633557496727983932087522312550381487361374613205567345914484481854713053610089761808776273246118233207043377147285436277238884250334912109895901320365840509540322284859902024124646562071779372789320982765795149608606101466423018572166240918462031958978113099954515926850465707 j.val
  caps := ![cap_adv350B0Span2_75_0,cap_adv350B0Span2_75_8,cap_adv350B0Span2_75_9,cap_adv350B0Span2_75_10,cap_adv350B0Span2_80_4]
  extra := asRow 0 0

private def leaf_adv350B0Span2_80_0 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4023640124193193052343657534786378597962817046806156485515341166109804508571212994998476031470351243617177162358276279079519633921316911830634929203168569250699784066813320747632418636257693062921580361581419842271145948478453015105082252753633410 (-1158574165581074080893/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_80_1 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 3722422001177005059123847956321694333175081654085970676950857526232550798597016804792924934954557419190704971632784143889344606519210994789238372989565472583682898819683385009759324854387651222755540485606857341312097676778026697549468958973026432 (-214368176123088351/50000000000000000:ℚ) true)
private def leaf_adv350B0Span2_80_2 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 3329067859420420556079025029584967771816175815366903178814391964868881208898303996203138144586249054647913290446468844451941678734492697651713258919733256803282756787489483743722073806752205157915798356241419716496592801000177104667440785129898114 (-1917155559003309/500000000000000:ℚ) true)
private def leaf_adv350B0Span2_80_3 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 3887189210845956035711271563484067416681848945176498306873228313577705068611748382676305444977990052619813554745760309972839550467062757814629335447449872139853913330824654608456452772442407435335301853045866615073789373414310725421294740567031936 (-22385684567321997/5000000000000000:ℚ) true)
private def leaf_adv350B0Span2_80_4 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 3986256838964781657526310951491452933344520950099074555742564888900047202150149881245037421000547338065919459891929123011080820204070106330982453662130878018774427527002598013397475868533559396488250008365907668856846138960029700447513003729174658 (-1147809940762832127633/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_80_5 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 3761055226548404480142341414374634433989749008413511875244150780001095948544975334663142926234597824681391356670391762900672195070184432414052986018369430396758351263756416944018333745747641491679919467103844733071894420206349504540653958540546178 (-4331859979538553/1000000000000000:ℚ) true)
private def leaf_adv350B0Span2_80_6 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 3841136985916174291555641653734281217534815932553772295511098228694795079568366698927173559240489526572771297338860342975330062018158314605427445785232073083574695206091119095075793198575214192558428377753207471158015314679512612494513323366498434 (-2212047736920803739/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_80 : ChartTree 29 5 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350B0Span2_80_0)
              (.leaf leaf_adv350B0Span2_80_1))
            (.leaf leaf_adv350B0Span2_80_2))
          (.leaf leaf_adv350B0Span2_80_3))
        (.leaf leaf_adv350B0Span2_80_4))
      (.leaf leaf_adv350B0Span2_80_5))
    (.leaf leaf_adv350B0Span2_80_6)

private theorem support_adv350B0Span2_80 : ∀ j, ((model_adv350B0Span2_80.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_80_0_valid : leaf_adv350B0Span2_80_0.Valid model_adv350B0Span2_80 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_80) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) leaf_adv350B0Span2_80_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_80_1_valid : leaf_adv350B0Span2_80_1.Valid model_adv350B0Span2_80 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_80) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B0Span2_80_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_80_2_valid : leaf_adv350B0Span2_80_2.Valid model_adv350B0Span2_80 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_80) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B0Span2_80_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_80_3_valid : leaf_adv350B0Span2_80_3.Valid model_adv350B0Span2_80 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_80) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B0Span2_80_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_80_4_valid : leaf_adv350B0Span2_80_4.Valid model_adv350B0Span2_80 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_80) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_80_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_80_5_valid : leaf_adv350B0Span2_80_5.Valid model_adv350B0Span2_80 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_80) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B0Span2_80_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_80_6_valid : leaf_adv350B0Span2_80_6.Valid model_adv350B0Span2_80 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_80) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B0Span2_80_6 (by decide +kernel)

private theorem valid_adv350B0Span2_80 : tree_adv350B0Span2_80.Valid model_adv350B0Span2_80 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_80_0_valid,leaf_adv350B0Span2_80_1_valid⟩,leaf_adv350B0Span2_80_2_valid⟩,leaf_adv350B0Span2_80_3_valid⟩,leaf_adv350B0Span2_80_4_valid⟩,leaf_adv350B0Span2_80_5_valid⟩,leaf_adv350B0Span2_80_6_valid⟩

theorem middlePrimal_replay_adv350B0Span2_80 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_80.orders model_adv350B0Span2_80.signs := by
    simpa only [model_adv350B0Span2_80,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_80.orders model_adv350B0Span2_80.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_80.orders model_adv350B0Span2_80.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_80.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_75_0_valid
    · exact cap_adv350B0Span2_75_8_valid
    · exact cap_adv350B0Span2_75_9_valid
    · exact cap_adv350B0Span2_75_10_valid
    · exact cap_adv350B0Span2_80_4_valid
  have hExtra : model_adv350B0Span2_80.extra.eval (chartPoint p X)≤model_adv350B0Span2_80.extra.bound := by
    simp only [model_adv350B0Span2_80,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_80.signs i (model_adv350B0Span2_80.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_80 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_80,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_80 valid_adv350B0Span2_80
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_75 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_76 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_77 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_78 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_79 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_80 p ha hb X h

#print axioms solution
