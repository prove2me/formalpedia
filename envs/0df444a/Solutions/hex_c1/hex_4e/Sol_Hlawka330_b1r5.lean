-- Prove2me | solution 1 for Hlawka330.b1r5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:27:01.828024+00:00
-- url     : https://prove2.me/submissions/7e8fe181-9096-4782-a730-a7d2e7781efe

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative537d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223298739553, 10223298739556), (10448060274808, 10448060274811), (10674271806388, 10674271806391),
  (10901920836905, 10901920836908), (11130995159481, 11130995159484), (11361482846868, 11361482846871), (11593372241132, 11593372241135),
  (11826651943846, 11826651943849), (12061310806781, 12061310806784), (12297337923054, 12297337923057), (12534722618697, 12534722618700),
  (12773454444640, 12773454444643), (13013523169063, 13013523169066), (13254918770112, 13254918770115), (13497631428940, 13497631428943),
  (13741651523078, 13741651523081), (13986969620089, 13986969620092), (14233576471510, 14233576471513), (14481463007060, 14481463007063),
  (14730620329094, 14730620329097), (14981039707296, 14981039707299), (15232712573596, 15232712573599), (15485630517298, 15485630517301),
  (15739785280410, 15739785280413), (15995168753163, 15995168753166), (16251772969708, 16251772969711), (16509590103994, 16509590103997),
  (16768612465794, 16768612465797), (17028832496900, 17028832496903), (17290242767452, 17290242767455), (17552835972418, 17552835972421),
  (17816604928200, 17816604928203), (18081542569368, 18081542569371), (18347641945516, 18347641945519), (18614896218230, 18614896218233),
  (18883298658174, 18883298658177), (19152842642266, 19152842642269), (19423521650969, 19423521650972), (19695329265668, 19695329265671),
  (19968259166142, 19968259166145), (20242305128120, 20242305128123), (20517461020927, 20517461020930), (20793720805199, 20793720805202),
  (21071078530686, 21071078530689), (21349528334118, 21349528334121), (21629064437150, 21629064437153), (21909681144366, 21909681144369),
  (22191372841352, 22191372841355), (22474133992832, 22474133992835), (22757959140855, 22757959140858), (23042842903052, 23042842903055),
  (23328779970933, 23328779970936), (23615765108249, 23615765108252), (23903793149397, 23903793149400), (24192858997871, 24192858997874),
  (24482957624771, 24482957624774), (24774084067345, 24774084067348), (25066233427578, 25066233427581), (25359400870825, 25359400870828),
  (25653581624480, 25653581624483), (25948770976686, 25948770976689), (26244964275082, 26244964275085), (26542156925581, 26542156925584),
  (26840344391191, 26840344391194)
]

def supportGridRelative537d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative537d160n64[i.val]!⟩

theorem supportGridValidRelative537d160n64 : supportGridRelative537d160n64.Valid (537/377:ℚ) (537/377:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0050_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(225191/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0050_0_valid : cap_relativeHlawka330Band1Box0050_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0050_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0050_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(225191/100000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0050_1_valid : cap_relativeHlawka330Band1Box0050_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0050_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0050_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(1032007/50000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0050_2_valid : cap_relativeHlawka330Band1Box0050_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0050_2) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0050_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1143849/100000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0050_3_valid : cap_relativeHlawka330Band1Box0050_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0050_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0050_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0050_4_valid : cap_relativeHlawka330Band1Box0050_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0050_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0050_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0050_5_valid : cap_relativeHlawka330Band1Box0050_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0050_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0050_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4993283984879/5000000000000:ℚ),(1299753/100000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0050_6_valid : cap_relativeHlawka330Band1Box0050_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0050_6) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9172638333/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9172638333/2500000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0050_7 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4978954091129/5000000000000:ℚ),(113131/4000000:ℚ),(224613/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0050_7_valid : cap_relativeHlawka330Band1Box0050_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0050_7) (p:=(67/20:ℚ)) (caps:=![⟨(9172638333/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9172638333/2500000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0050_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954061506579/10000000000000:ℚ),(32229/1562500:ℚ),(32229/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0050_8_valid : cap_relativeHlawka330Band1Box0050_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0050_8) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0050_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1032007/50000000:ℚ),(1143849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0050_9_valid : cap_relativeHlawka330Band1Box0050_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0050_9) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0050_10 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(112521/50000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0050_10_valid : cap_relativeHlawka330Band1Box0050_10.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0050_10) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0050 : ChartReplay 64 157 11 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative537d160n64 (by decide) (537/377:ℚ) 181734148181229251869948989492379846932004181597086883930729309351360282793840189321450622079525935407191562727674208869087873715590295369332960859063692301628503920116417957280169166640517572234611632474084759862839376557635452543164093540710006093264857390822886224568423170170823002410175572592079318478218732535069995451865558621532349841935584071445516692617006172069807348980931536552121827786538301689502424243757986625155103102121272023381772230367091278055334496846403679079128528077072245023729048717310272629205013571883637633694689258219986859256783662616742004045169197935138514968589677948157289959227011718965504622860383344745076246616102925553395132094286967007886942122302713531352811210432580980517438699593136945113873935191571315615989875675261162034667467621611453121733498323134163910345221879550440443156179847167458964332850375796271036454980634226428283487616460529074718498048759495595741992115128874981604479475635901059531251211972952541027325119640314781849159005086850961320756991427251977935441483534826192770917913122408631851808932802486680432447097150782057912084794346228085539350225382946676001025367421752038673356394081340691904039398091930899212861763463228732091642180798009321821298482667826229490517363984610267563890636902282062564592238102571165585463607857647516530907658354541504674789476248798844258190674557408526162271061049231486099262705769148768653299182583620035071417943075937810988516874497565254449507795263221989976731978186289546959866189311114504980378701081444893517830230578573595773081661982012230563665844442725049534324590013917852793431501971076175177952220626357541846841101728813630466289286155423857637990521501915054145495039255945290236185477252523371230276980992153783016554350695284929782308983526286812090615063189259948713320473462892343039874187860173090191418563414390300580497075159369592347929499569664547949833380923392316964664140547546606193321844634027386071677326104564097274764945312536697813929184951669606504780332091541567727134102253961624744622564979952500969208197805071450652004319443955071505392685296339492620192255814733058454547892983115965627322214527824767830024858055929264835350750164054553747595198322974118997028244524782912845990459701663601963206652207459985579677677359184469295567600951044358622828631731050467426039127928856528173793042092133886110842554151839990296896763113133853196970034895102733373471634985152166965187928778504015232528137582266150164108147172757109424965676151486166064035996609887173136613632711406738638997525651110383757761794741721807982609003309955154705780746841100769656696204884133736927173419120783738226167971120845621499772843256234701526936589140358621022388942256964567208546008505726762177663244418041110673819940253945636195797049208934724260568236560402283944991629494259799840791571566063972763585669390972732013822514516328047365160610652203603851192501692440762603834593342075639137270855486352943116172042871441127517300649239282477318943328518545837967071276217687375362627631154052694099920725133744575228935342505881780872534704515561832351147682458348019427295535756075334125530108299462933620548180453191905498388633582216954635956549314735155960333634511707799599645002963832663506068342354457185726501200539272648892801197154208461386038096073148175931581073029052060542911533993357698618872848355609344662087650774707117023959996608716538477394464472292941432817105180548508566420461012792445093360212640845845078232950866467518907744956530647790465171095710133342699693711233375913419624112468933763519835597726547118724369629601526453337485964731618191310632144511454225775848078151506322803195314714078272328498303894674588625941538431665954443345325153005614263518735771224481826387131153341250913210882737149935057244298126384356024526778255507427984659184413579397020569512881540936902934670099487572876706565386703716684023810794428912187669281788412402428324016407098867528752762717382496215085974191747010051744695266613798127304081998158862267544072397559671595943847485261721799789768137378662503 j.val
  caps := ![cap_relativeHlawka330Band1Box0050_0,cap_relativeHlawka330Band1Box0050_1,cap_relativeHlawka330Band1Box0050_2,cap_relativeHlawka330Band1Box0050_3,cap_relativeHlawka330Band1Box0050_4,cap_relativeHlawka330Band1Box0050_5,cap_relativeHlawka330Band1Box0050_6,cap_relativeHlawka330Band1Box0050_7,cap_relativeHlawka330Band1Box0050_8,cap_relativeHlawka330Band1Box0050_9,cap_relativeHlawka330Band1Box0050_10]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0050_0 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3737273284228773647980611781400858123724626764088720937695427311645714683406431763893293223573229504142703371331282126007537322878566345340300246858190360265765527765033282954592203592896857585241280561659411725528346540635830710425548073395028224 (-1076117178679781691/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_1 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3736745443164389887536309511564875480073163682961806877741143438528724538597753659926088724465764490554018167531785016777895141636239951401499668588316128283667948412721875931128161767252774558065047915025973651847045230793795555763309312465535104 (-537982597521569283/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_2 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3737202983560983500881827376398884118547850413904360960290770342198912945254883530017168730698048260965462279305281641884287146612189711565292567954136716276996760855785463252408040663918991869147981871109347634303790711990242245010034710029009152 (-215219385406564393/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_3 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3736721688362972360574357451184922717631889924002345407856096346085508669936715009096077962722884547616615980628643868071799722364454120052695008050262086765737962531049728606416299030438925471223657812630094056400947932741226141110176718167580800 (-537979174882684197/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_4 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3722257176195241759680548914253544908463307091743047378899894796103272043089791659348204712046422375521175334640268750430422290552893075942965493829252348636049233857327160723244509178927414593736800230240082287410341457261202830433873331603742850 (-8373385940555767/1953125000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_5 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3737349237080673269007113199298239266933285908693857598381703840868972445778349076240257237250558279552037504227684199512403726829881936926920500968983895557458788223504280220901418476245207019700465405977143172645094845987600620496429422270218501 (-8609112270558399/2000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_6 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3737153207875118655441145340973060340714628475955458514113021886694743687508044929955621229503693232394595385253307242525376519269047988232962044538890703783021201406415128466039413995009768450554539847900025452680701323399347428191761337269354752 (-538041305879988539/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_7 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3734816563708090644113671160305733149475162602701222026940296315666276260722698377485323488686477043676863128489341400999342397929594451152462749430672617141845686809144345319719958440410747477550493714460661582204086159283659960682007639706042624 (-1075409804760965307/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_8 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3736658628742105347181200017066058799577388835188532972160098257055355484666833778964681293659522839486245012632369636857448158833807498987693633974492697425491484656213882460516176756274954180726203374457136230085799371392744618341392097261412480 (-134492522406966743/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_9 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3737277790347902205446160404594629076362796244763765598267814164312267273074367842490408325082288148382796220029488603486736582322203381107650069834587009859720448806804732548004183505529492964200060236977164966073576587352048662977451647193055488 (-269029617973703321/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_10 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3735323645368166170472948396289950944768129088187473433920387474346489018817261840286311618583430189321273549428392062730192094489536113860929875060930074180176425355395020151921764891510417704975594212235831073847658887744923045235253242025738496 (-1075555785976930641/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_11 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3736010607136340766972937319113920422480451248847493081705046276261422411235398393842870414607082104126480536305917942769937092890603500229322199490312958314193882161840069662931385068292228714534370349756096279792268168495047947293266682541768960 (-1075753600845281203/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_12 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3737147972441912035945322642251149946092681913906748588561577293720914177826812482090096780095462981401971151782452176760581971389678041663977832935046422924880441467464135908278728996702254276338645528778906554942202351502735728499861367817707648 (-1076081106074821281/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_13 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3736427123616013762999454636492716956140061675708464432480661528929811358882007497245886403066810289396550720696928462910404262615382593065928833688436440290450204704629745346644785840440772629323423967517797086358734781805162323146329632297976064 (-1075873561567723371/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_14 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3736096640150683875106502082866118635145172965132082130973117256373437191100217233465852898539841137008288622140540401485318024333038802733504692099936805763075017058218715414442312711314592156088226867017506997686470697070109725587211762387550336 (-67236147710769801/15625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_15 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3736715358958647163647281969204621701758606758193979557482856162811498998980724248014264156764096632511122374595550478671678608443878143224747967777256357109824547210271827094819408740132728352601477228208404521187851775600174887298920486911082752 (-4303826137159929/1000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_16 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3736484791522085395898697422051424590872497165351246279876901963467389998497780642351083484433976684244654567648829645762475578885215723923057161841797223839412034319861426021369103051320854392687066980014153945276979665363751899745375160938004738 (-8607121055696757/2000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_17 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3737190012189156573609414009130895813801759454389878867068244526501512014455639335077534545707580644431826601592761635695221663360616811683037710866686118771149341420299151536152831275434103470465967467242541911523394295945202391170907825770811522 (-1076093209266843913/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_18 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3735894463869324684391956891829306040006140291968190945908793200661662015097524254720197402412123460038852271351711064487006832961002272407358600595133674844845322684599786016021753743079541090178723968541868589548968035395149458641673795922297092 (-537860083192133303/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_19 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3736409099139499594232235610119886293173562160284794870339367120140230993146628024319633369222837308368316661674536429658916207155394078277617123208548164836745651009098228923259003052053401031771596263327478820059438932815496212168345909495070980 (-1075868378388636057/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_20 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3737313526737753002655501767864892868441288741163774044496146454841837385999690396777454141106272099795632140640964020298121170073572262616509740775190757408686711105687061898252749247117053464026264059342722152585255153783588229022548089478054148 (-538064376741956063/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0050_21 : ReplayLeaf 157 11 := (decodeReplayLeaf 16 3736351248904908359489610904575577848720818702225722827838205693930017839155734792628337347374856935347872114233461440944194271389501588215025884436793694907504805147924590559343446972296861486032750573389107109583694223750750587517668810198339714 (-1075851669595228597/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0050 : ChartTree 157 11 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0050_0)
            (.leaf leaf_relativeHlawka330Band1Box0050_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0050_2)
            (.leaf leaf_relativeHlawka330Band1Box0050_3)))
        (.leaf leaf_relativeHlawka330Band1Box0050_4))
      (.leaf leaf_relativeHlawka330Band1Box0050_5))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0050_6)
                (.leaf leaf_relativeHlawka330Band1Box0050_7))
              (.leaf leaf_relativeHlawka330Band1Box0050_8))
            (.split 0 false
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0050_9)
                  (.leaf leaf_relativeHlawka330Band1Box0050_10))
                (.leaf leaf_relativeHlawka330Band1Box0050_11))
              (.leaf leaf_relativeHlawka330Band1Box0050_12)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0050_13)
              (.leaf leaf_relativeHlawka330Band1Box0050_14))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0050_15)
              (.leaf leaf_relativeHlawka330Band1Box0050_16))))
        (.leaf leaf_relativeHlawka330Band1Box0050_17))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0050_18)
            (.leaf leaf_relativeHlawka330Band1Box0050_19))
          (.leaf leaf_relativeHlawka330Band1Box0050_20))
        (.leaf leaf_relativeHlawka330Band1Box0050_21)))

private def supportIndex_relativeHlawka330Band1Box0050 {n : ℕ} (start : ℕ) (h : start+n≤157)
    (j : Fin n) : Fin 157 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0050_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0050.support (supportIndex_relativeHlawka330Band1Box0050 0 (by decide) j)).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0050_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0050.support (supportIndex_relativeHlawka330Band1Box0050 64 (by decide) j)).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0050_through157 : ∀ j : Fin 29, ((model_relativeHlawka330Band1Box0050.support (supportIndex_relativeHlawka330Band1Box0050 128 (by decide) j)).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0050 : ∀ j, ((model_relativeHlawka330Band1Box0050.support j).witness).Valid supportGridRelative537d160n64 (537/377:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0050 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0050_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0050 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0050_through128 a
    rwa [hEq] at hValid
  by_cases ht157 : j.val<157
  · let a : Fin 29 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0050 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0050_through157 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0050_0_valid : leaf_relativeHlawka330Band1Box0050_0.Valid model_relativeHlawka330Band1Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0050_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_1_valid : leaf_relativeHlawka330Band1Box0050_1.Valid model_relativeHlawka330Band1Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0050_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_2_valid : leaf_relativeHlawka330Band1Box0050_2.Valid model_relativeHlawka330Band1Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0050_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_3_valid : leaf_relativeHlawka330Band1Box0050_3.Valid model_relativeHlawka330Band1Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0050_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_4_valid : leaf_relativeHlawka330Band1Box0050_4.Valid model_relativeHlawka330Band1Box0050 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0050_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_5_valid : leaf_relativeHlawka330Band1Box0050_5.Valid model_relativeHlawka330Band1Box0050 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0050_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_6_valid : leaf_relativeHlawka330Band1Box0050_6.Valid model_relativeHlawka330Band1Box0050 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0050_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_7_valid : leaf_relativeHlawka330Band1Box0050_7.Valid model_relativeHlawka330Band1Box0050 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0050_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_8_valid : leaf_relativeHlawka330Band1Box0050_8.Valid model_relativeHlawka330Band1Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0050_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_9_valid : leaf_relativeHlawka330Band1Box0050_9.Valid model_relativeHlawka330Band1Box0050 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0050_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_10_valid : leaf_relativeHlawka330Band1Box0050_10.Valid model_relativeHlawka330Band1Box0050 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0050_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_11_valid : leaf_relativeHlawka330Band1Box0050_11.Valid model_relativeHlawka330Band1Box0050 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0050_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_12_valid : leaf_relativeHlawka330Band1Box0050_12.Valid model_relativeHlawka330Band1Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0050_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_13_valid : leaf_relativeHlawka330Band1Box0050_13.Valid model_relativeHlawka330Band1Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0050_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_14_valid : leaf_relativeHlawka330Band1Box0050_14.Valid model_relativeHlawka330Band1Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0050_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_15_valid : leaf_relativeHlawka330Band1Box0050_15.Valid model_relativeHlawka330Band1Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0050_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_16_valid : leaf_relativeHlawka330Band1Box0050_16.Valid model_relativeHlawka330Band1Box0050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0050_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_17_valid : leaf_relativeHlawka330Band1Box0050_17.Valid model_relativeHlawka330Band1Box0050 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0050_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_18_valid : leaf_relativeHlawka330Band1Box0050_18.Valid model_relativeHlawka330Band1Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0050_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_19_valid : leaf_relativeHlawka330Band1Box0050_19.Valid model_relativeHlawka330Band1Box0050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0050_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_20_valid : leaf_relativeHlawka330Band1Box0050_20.Valid model_relativeHlawka330Band1Box0050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0050_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0050_21_valid : leaf_relativeHlawka330Band1Box0050_21.Valid model_relativeHlawka330Band1Box0050 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0050) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0050_21 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0050 : tree_relativeHlawka330Band1Box0050.Valid model_relativeHlawka330Band1Box0050 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0050_0_valid,leaf_relativeHlawka330Band1Box0050_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0050_2_valid,leaf_relativeHlawka330Band1Box0050_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0050_4_valid⟩,leaf_relativeHlawka330Band1Box0050_5_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0050_6_valid,leaf_relativeHlawka330Band1Box0050_7_valid⟩,leaf_relativeHlawka330Band1Box0050_8_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0050_9_valid,leaf_relativeHlawka330Band1Box0050_10_valid⟩,leaf_relativeHlawka330Band1Box0050_11_valid⟩,leaf_relativeHlawka330Band1Box0050_12_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0050_13_valid,leaf_relativeHlawka330Band1Box0050_14_valid⟩,⟨leaf_relativeHlawka330Band1Box0050_15_valid,leaf_relativeHlawka330Band1Box0050_16_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0050_17_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0050_18_valid,leaf_relativeHlawka330Band1Box0050_19_valid⟩,leaf_relativeHlawka330Band1Box0050_20_valid⟩,leaf_relativeHlawka330Band1Box0050_21_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0050 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(537/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0050.orders model_relativeHlawka330Band1Box0050.signs := by
    simpa only [model_relativeHlawka330Band1Box0050,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0050.orders model_relativeHlawka330Band1Box0050.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0050.orders model_relativeHlawka330Band1Box0050.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0050.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0050_0_valid
    · exact cap_relativeHlawka330Band1Box0050_1_valid
    · exact cap_relativeHlawka330Band1Box0050_2_valid
    · exact cap_relativeHlawka330Band1Box0050_3_valid
    · exact cap_relativeHlawka330Band1Box0050_4_valid
    · exact cap_relativeHlawka330Band1Box0050_5_valid
    · exact cap_relativeHlawka330Band1Box0050_6_valid
    · exact cap_relativeHlawka330Band1Box0050_7_valid
    · exact cap_relativeHlawka330Band1Box0050_8_valid
    · exact cap_relativeHlawka330Band1Box0050_9_valid
    · exact cap_relativeHlawka330Band1Box0050_10_valid
  have hExtra : model_relativeHlawka330Band1Box0050.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0050.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0050,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0050.signs i (model_relativeHlawka330Band1Box0050.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0050 p (67/20 : ℝ) (537/160:ℚ) (537/377:ℚ) supportGridRelative537d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative537d160n64,support_relativeHlawka330Band1Box0050,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0050 valid_relativeHlawka330Band1Box0050
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(537/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0050 p ha hb X h he ht

#print axioms solution
