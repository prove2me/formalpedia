-- Prove2me | solution 1 for Hlawka330.b0r8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:54:45.142248+00:00
-- url     : https://prove2.me/submissions/d8a2a5d2-521c-443c-9615-ce3873fcb28d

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

def gridExponentsRelative53d16n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224571486363, 10224571486366), (10450642030698, 10450642030701), (10678198698519, 10678198698522),
  (10907228858977, 10907228858980), (11137720173358, 11137720173361), (11369660584175, 11369660584178), (11603038304822, 11603038304825),
  (11837841809744, 11837841809747), (12074059825099, 12074059825102), (12311681319877, 12311681319880), (12550695497451, 12550695497454),
  (12791091787525, 12791091787528), (13032859838468, 13032859838471), (13275989510000, 13275989510003), (13520470866213, 13520470866216),
  (13766294168913, 13766294168916), (14013449871254, 14013449871257), (14261928611658, 14261928611661), (14511721207994, 14511721207997),
  (14762818652018, 14762818652021), (15015212104035, 15015212104038), (15268892887804, 15268892887807), (15523852485636, 15523852485639),
  (15780082533711, 15780082533714), (16037574817571, 16037574817574), (16296321267801, 16296321267804), (16556313955884, 16556313955887),
  (16817545090215, 16817545090218), (17080007012265, 17080007012268), (17343692192907, 17343692192910), (17608593228866, 17608593228869),
  (17874702839314, 17874702839317), (18142013862583, 18142013862586), (18410519253008, 18410519253011), (18680212077880, 18680212077883),
  (18951085514506, 18951085514509), (19223132847383, 19223132847386), (19496347465463, 19496347465466), (19770722859520, 19770722859523),
  (20046252619609, 20046252619612), (20322930432601, 20322930432604), (20600750079821, 20600750079824), (20879705434747, 20879705434750),
  (21159790460800, 21159790460803), (21440999209197, 21440999209200), (21723325816882, 21723325816885), (22006764504516, 22006764504519),
  (22291309574545, 22291309574548), (22576955409311, 22576955409314), (22863696469243, 22863696469246), (23151527291088, 23151527291091),
  (23440442486204, 23440442486207), (23730436738912, 23730436738915), (24021504804884, 24021504804887), (24313641509590, 24313641509593),
  (24606841746792, 24606841746795), (24901100477077, 24901100477080), (25196412726437, 25196412726440), (25492773584892, 25492773584895),
  (25790178205146, 25790178205149), (26088621801294, 26088621801297), (26388099647552, 26388099647555), (26688607077034, 26688607077037),
  (26990139480557, 26990139480560)
]

def supportGridRelative53d16n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative53d16n64[i.val]!⟩

theorem supportGridValidRelative53d16n64 : supportGridRelative53d16n64.Valid (53/37:ℚ) (53/37:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0080_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(126821/50000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_0_valid : cap_relativeHlawka330Band0Box0080_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_1_valid : cap_relativeHlawka330Band0Box0080_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_2_valid : cap_relativeHlawka330Band0Box0080_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_3_valid : cap_relativeHlawka330Band0Box0080_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_3) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_4_valid : cap_relativeHlawka330Band0Box0080_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_5_valid : cap_relativeHlawka330Band0Box0080_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_6 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1997073421887/2000000000000:ℚ),(1424273/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_6_valid : cap_relativeHlawka330Band0Box0080_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_6) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(3989368901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3989368901/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_7 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9954908581161/10000000000000:ℚ),(381091/12500000:ℚ),(252939/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_7_valid : cap_relativeHlawka330Band0Box0080_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_7) (p:=(33/10:ℚ)) (caps:=![⟨(3989368901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3989368901/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(253457/100000000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_8_valid : cap_relativeHlawka330Band0Box0080_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1997073421887/2000000000000:ℚ),(1424273/100000000:ℚ),(10297/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_9_valid : cap_relativeHlawka330Band0Box0080_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_9) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(3989368901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3989368901/1000000000000:ℚ),(531341897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_10 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9954908580389/10000000000000:ℚ),(381091/12500000:ℚ),(51379/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_10_valid : cap_relativeHlawka330Band0Box0080_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_10) (p:=(33/10:ℚ)) (caps:=![⟨(3989368901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3989368901/1000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(531341897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(10297/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_11_valid : cap_relativeHlawka330Band0Box0080_11.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_11) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(531341897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_12 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4991421885889/5000000000000:ℚ),(178021/12500000:ℚ),(455429/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_12_valid : cap_relativeHlawka330Band0Box0080_12.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_12) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(3989368901/1000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(3989368901/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_13 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9952393281161/10000000000000:ℚ),(381063/12500000:ℚ),(454499/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_13_valid : cap_relativeHlawka330Band0Box0080_13.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_13) (p:=(33/10:ℚ)) (caps:=![⟨(3989368901/1000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(3989368901/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_14 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4986345835889/5000000000000:ℚ),(139771/6250000:ℚ),(455429/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_14_valid : cap_relativeHlawka330Band0Box0080_14.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_14) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_15 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975233367139/5000000000000:ℚ),(1746/78125:ℚ),(1746/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_15_valid : cap_relativeHlawka330Band0Box0080_15.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_15) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0080_16 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(2236501/100000000:ℚ),(155521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0080_16_valid : cap_relativeHlawka330Band0Box0080_16.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0080_16) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0080 : ChartReplay 64 131 17 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative53d16n64 (by decide) (53/37:ℚ) 6993606812709486247048719582639005213561705878413445837563406172945950341528370329316844913305490060252157296985085185214846187175837661161126748357777938248996088701090337401005132563484192287929672231396417905667681850409811296266783355994295470764808204706335158133500835115858908130111571502415985855491073618211302482948129400285978082792238661966293219339357967696463024770062994683326517682675707251885012993620437268917221993918407205485920331161551445284868830635180719370616234557910520803156096139707964465760630519284256093992442146458791577684888095158089853173451860907401934279741228988615129998864693232610660612642541948890363524794415248597057315203657934719146231710089886992794327319305964005010297360742155907383463120334668327564387703055702799529965912329580920946315373868443160705404302861509269873331573588708077625726073367875099307430538040491126303822824848012898121558830196376066530106389647895540464957253228967043130198584116015758466134141487572428223315668359028827538168733346561229449645131689683643492758624602110450130623481101976659495140815553584450841665082331940319161531200334535126267160300421375169488553761809912694429987621232989734198685308739756599077121831766419466624568457133051830096277593320576766582465304681037547633121703270147318572676820496765765675292937990165813746282635235301785937716454193529609998923474788505799963744243357903168302156574501335820384092392390839406611348877875709888962443608168906337898205329795114829743788585886054142967933161407233144914256887783719085843683667906861357988022732331939282419143542560777773476323301484836149781053768355097627525466078755089987236498741155700073990390087048956403220537510764331325446322739740564295846328426825613503389294605569758883826938392101105241803313909714162808469121086013740920526961876723283346434515342103602873529071976383766844201891563982758289346869839153441032530907720032622655799075163179428578967963937077496284186300372112639646288803653854890721665067909036661859005143875581565343656684524443994419473963090327652013069045164442812660663400408373780741566097808578138032383069915788945611828089804269235881497133028989238082446292512655792392569435065182362007599562178740420583855280968287193921457825746695333790997009130357445348534277789785395286864814590850211215604665436088862066288401335681165099581581646785646002761750318380527294960264564528150228468556466188247031161015895030659141732227168361290430992700888772889892168932152642125655461986465784944899071380438999376711872164345756217246962321299185860032588096162938987331462472651219840262268396347552702685931647773168653588768661653477020035524974043954132733246674059086887963435180079080799587962020404385331366959459309164177180119474056805327653715030552106851561523771270235231643013977782216262124594561744724215536890857083713921617798348983393682093836747683671056624489924455217461459397288963811295177578891018306643920903343602073923136384211071391179766232876540283348608379100960371293373140740712745040832717556604330551377631560593806238587648788568477842417153335428409885464179656423760569608402741476234998009704538472400769482578046066497009420883984256111058509943028067862784486963547533520119383945272012061028330137221195535034040929645317936926814525428818185189408121085510308695941734488091510647846120480562296493091434566782973302422091887920785616 j.val
  caps := ![cap_relativeHlawka330Band0Box0080_0,cap_relativeHlawka330Band0Box0080_1,cap_relativeHlawka330Band0Box0080_2,cap_relativeHlawka330Band0Box0080_3,cap_relativeHlawka330Band0Box0080_4,cap_relativeHlawka330Band0Box0080_5,cap_relativeHlawka330Band0Box0080_6,cap_relativeHlawka330Band0Box0080_7,cap_relativeHlawka330Band0Box0080_8,cap_relativeHlawka330Band0Box0080_9,cap_relativeHlawka330Band0Box0080_10,cap_relativeHlawka330Band0Box0080_11,cap_relativeHlawka330Band0Box0080_12,cap_relativeHlawka330Band0Box0080_13,cap_relativeHlawka330Band0Box0080_14,cap_relativeHlawka330Band0Box0080_15,cap_relativeHlawka330Band0Box0080_16]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0080_0 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3640630234717310149359515628339994989485512841994104676792612819712043711562060193514220903382106463832482599080457365363688606749043599240645835496546347214243945882722610434758021472471189320541238355502998566129855393533363703006195849412042881 (-41931583908413613/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_1 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3640432981305980761341402343890094250858196000943019542266942670166877759185610150080334613631252209146789376648788810662765482662729950148795618706069196431181584743909847297731097336703407375247483000306307446707322262095696791663348371961847937 (-1048232789372014317/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_2 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3620203397628535586497381828121230499214837239408352765908424130214954888251957264382031038437713322351428887111906749222443720881257709207549931431774299687257414317169688251284575139835637258567664638320734136909165896590872836402637403185741953 (-208481572082475459/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_3 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3641365044698426751090861225748792987630605236942329982329822089524866881042935340232185665396123786001342927058289141976875828318750494814905627311788138121201906620204185085968125359366931240435950003427446509197771583521339373482126989835022465 (-32765661643632453/7812500000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_4 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3641629785708957537365158672401129376646605856377982591087004239726707528924876859490839993349967969386151553031970484549211538181809577766969877531024941048028799283629729166316344777746657910779854233509777356067088931769670453417331158094610694 (-41943096975089691/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_5 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3640732547063764569447600873326048289231129550708078563688807212825774848041853756944274259655927610202816487815528266988155517122907892118652040171681326428451558453388896025075793328143373633758393630324184582042399952538460995720923600863322240 (-2096638150233937671/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_6 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3632666098932107227289746012078295890848018982965516271613695340432929222380183275626247000855423819745471664018445996590665126721258325846330829277954795409909139243990726857235936456108789464246758105761721796366800091553319502851377195626168579 (-2091992775450367581/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_7 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3641579463037533818660742478759876942530798123565917411207410929357570477198474538911887959565387859966607241677035942480193716070820941104565790581455360873536322889589070768311793145511223573893343525063904729625383005324288046219820681655464067 (-262140730859564337/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_8 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3640979498020163063146591230935102591427151901623605023237179505538558075625908529487132481385298204109093358034931596415036484730123572383471464359003277694279564997009944683719979740817697293728845261153069278012836746499631421319031931640180864 (-65524385762189217/15625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_9 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3640893959897516657708684914057817866616517544164245973228400920583882697968902868466754773426711039018365538264357795607080352119121580753688280847427811742028041448268538150588825319590682367381858423745650813786378074631594518365196894236516483 (-2096731079583896997/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_10 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3641824356286353856676258225349129270602332198497173002030083476161962744842358698096043440764663223157447328214154950426723977785877252308706675967072035651685524169551328452207455857772022578815028308366790713492180277656393597263633655246520588 (-1310791792825497/312500000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_11 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3641249500510832458945652941363438429736662272901519817527044552859817168315538333577763638745668140912478207534023201469827710039631566258623923845380803277075180302645376446578049170906010905679702364946643515678174519344623486961462702247075968 (-131058489381555471/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_12 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3641098063651797555718324461592452734093851633024505488912481767722624970024808241052093079951302468218536984429964984351282554230626748033209077654975828797498794690519803773031876834026875585693026894763126272952023214569214748947281823244910862 (-2096848611984743139/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_13 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3635156133478023576145867782565826778000540726310283738214306046632655710482905391305311419320639973495249208836562256333427385288743772673161317821872152385111214429319978778172521073522787489166968063968634702976140123599727055992494563279405315 (-418685347774383291/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_14 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3641050007063404308503913475964933777813244399635640465278223004768360991308449445035476082574915249838286732759146104594432546410796809690303767799683428243014762397272458732733001677701888573121318709183887837508889922796880080077905170505023618 (-2096820921039151227/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_15 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3641667553759456223756610226402633710886420703839634866299009779396910752732753623169264677614708576667853199412037921555012353497170968866261749266242296782974329733949025290951227144832149671998513706923992421154859014124965438102158909164478594 (-2097176552278983693/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_16 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3639471667209596634404733616113062621368774735466536667551404878023114636380057278041590171561486551159199385901877027434397665795255085134102402880414908527225513808738771243400663023172714836127482242492664257788874387253009707559281797575639312 (-20959119957430539/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_17 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3640565508092834766297304875836789815356972464342497158649717772620640887258955733628145064580316924270716706859982462724506431868531357684386407661488639077180734247333655262790726870447609100578190818533544347673167503014216100908019431699022083 (-419308389055630923/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_18 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3641241452009035813641293512618005943426980590170836933023709153074397994537416121656098701442776875608736529694987335141146463518752878559332186548765560742263859194077784358414228721350127040628624451238591100965218181503915039468177502603739395 (-2096931170554661259/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_19 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3641630384788379187066953467536506581682754647529738003732618888774484581313003120054682544684169667120466095942487674871688060445633423461404910660057039389237070120548562349382171951577517163296281409372748298203072001323323778446278438694617218 (-524288791026216327/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0080_20 : ReplayLeaf 131 17 := (decodeReplayLeaf 16 3640874450745913659805045442605385695778626502988507212602415163861157638137970207045733060974320113897381798563892013870375716865650206292890933549011331275506152736166411804093416827206201230216141921214389182421413226610826262554936622635450640 (-524179971092727/125000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0080 : ChartTree 131 17 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0080_0)
          (.leaf leaf_relativeHlawka330Band0Box0080_1))
        (.leaf leaf_relativeHlawka330Band0Box0080_2))
      (.leaf leaf_relativeHlawka330Band0Box0080_3))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band0Box0080_4)
                (.leaf leaf_relativeHlawka330Band0Box0080_5))
              (.leaf leaf_relativeHlawka330Band0Box0080_6))
            (.split 2 true
              (.split 0 true
                (.split 1 false
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band0Box0080_7)
                    (.leaf leaf_relativeHlawka330Band0Box0080_8))
                  (.leaf leaf_relativeHlawka330Band0Box0080_9))
                (.split 1 false
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band0Box0080_10)
                    (.leaf leaf_relativeHlawka330Band0Box0080_11))
                  (.leaf leaf_relativeHlawka330Band0Box0080_12)))
              (.leaf leaf_relativeHlawka330Band0Box0080_13)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0080_14)
            (.leaf leaf_relativeHlawka330Band0Box0080_15)))
        (.leaf leaf_relativeHlawka330Band0Box0080_16))
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0080_17)
            (.leaf leaf_relativeHlawka330Band0Box0080_18))
          (.leaf leaf_relativeHlawka330Band0Box0080_19))
        (.leaf leaf_relativeHlawka330Band0Box0080_20)))

private def supportIndex_relativeHlawka330Band0Box0080 {n : ℕ} (start : ℕ) (h : start+n≤131)
    (j : Fin n) : Fin 131 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0080_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0080.support (supportIndex_relativeHlawka330Band0Box0080 0 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0080_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0080.support (supportIndex_relativeHlawka330Band0Box0080 64 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0080_through131 : ∀ j : Fin 3, ((model_relativeHlawka330Band0Box0080.support (supportIndex_relativeHlawka330Band0Box0080 128 (by decide) j)).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0080 : ∀ j, ((model_relativeHlawka330Band0Box0080.support j).witness).Valid supportGridRelative53d16n64 (53/37:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0080 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0080_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0080 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0080_through128 a
    rwa [hEq] at hValid
  by_cases ht131 : j.val<131
  · let a : Fin 3 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0080 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0080_through131 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0080_0_valid : leaf_relativeHlawka330Band0Box0080_0.Valid model_relativeHlawka330Band0Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0080_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_1_valid : leaf_relativeHlawka330Band0Box0080_1.Valid model_relativeHlawka330Band0Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0080_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_2_valid : leaf_relativeHlawka330Band0Box0080_2.Valid model_relativeHlawka330Band0Box0080 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0080_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_3_valid : leaf_relativeHlawka330Band0Box0080_3.Valid model_relativeHlawka330Band0Box0080 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0080_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_4_valid : leaf_relativeHlawka330Band0Box0080_4.Valid model_relativeHlawka330Band0Box0080 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0080_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_5_valid : leaf_relativeHlawka330Band0Box0080_5.Valid model_relativeHlawka330Band0Box0080 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0080_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_6_valid : leaf_relativeHlawka330Band0Box0080_6.Valid model_relativeHlawka330Band0Box0080 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0080_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_7_valid : leaf_relativeHlawka330Band0Box0080_7.Valid model_relativeHlawka330Band0Box0080 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0080_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_8_valid : leaf_relativeHlawka330Band0Box0080_8.Valid model_relativeHlawka330Band0Box0080 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0080_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_9_valid : leaf_relativeHlawka330Band0Box0080_9.Valid model_relativeHlawka330Band0Box0080 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0080_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_10_valid : leaf_relativeHlawka330Band0Box0080_10.Valid model_relativeHlawka330Band0Box0080 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0080_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_11_valid : leaf_relativeHlawka330Band0Box0080_11.Valid model_relativeHlawka330Band0Box0080 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0080_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_12_valid : leaf_relativeHlawka330Band0Box0080_12.Valid model_relativeHlawka330Band0Box0080 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0080_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_13_valid : leaf_relativeHlawka330Band0Box0080_13.Valid model_relativeHlawka330Band0Box0080 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band0Box0080_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_14_valid : leaf_relativeHlawka330Band0Box0080_14.Valid model_relativeHlawka330Band0Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0080_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_15_valid : leaf_relativeHlawka330Band0Box0080_15.Valid model_relativeHlawka330Band0Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0080_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_16_valid : leaf_relativeHlawka330Band0Box0080_16.Valid model_relativeHlawka330Band0Box0080 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0080_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_17_valid : leaf_relativeHlawka330Band0Box0080_17.Valid model_relativeHlawka330Band0Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0080_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_18_valid : leaf_relativeHlawka330Band0Box0080_18.Valid model_relativeHlawka330Band0Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0080_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_19_valid : leaf_relativeHlawka330Band0Box0080_19.Valid model_relativeHlawka330Band0Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0080_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0080_20_valid : leaf_relativeHlawka330Band0Box0080_20.Valid model_relativeHlawka330Band0Box0080 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0080) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0080_20 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0080 : tree_relativeHlawka330Band0Box0080.Valid model_relativeHlawka330Band0Box0080 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0080_0_valid,leaf_relativeHlawka330Band0Box0080_1_valid⟩,leaf_relativeHlawka330Band0Box0080_2_valid⟩,leaf_relativeHlawka330Band0Box0080_3_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0080_4_valid,leaf_relativeHlawka330Band0Box0080_5_valid⟩,leaf_relativeHlawka330Band0Box0080_6_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0080_7_valid,leaf_relativeHlawka330Band0Box0080_8_valid⟩,leaf_relativeHlawka330Band0Box0080_9_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0080_10_valid,leaf_relativeHlawka330Band0Box0080_11_valid⟩,leaf_relativeHlawka330Band0Box0080_12_valid⟩⟩,leaf_relativeHlawka330Band0Box0080_13_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0080_14_valid,leaf_relativeHlawka330Band0Box0080_15_valid⟩⟩,leaf_relativeHlawka330Band0Box0080_16_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0080_17_valid,leaf_relativeHlawka330Band0Box0080_18_valid⟩,leaf_relativeHlawka330Band0Box0080_19_valid⟩,leaf_relativeHlawka330Band0Box0080_20_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0080 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(53/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0080.orders model_relativeHlawka330Band0Box0080.signs := by
    simpa only [model_relativeHlawka330Band0Box0080,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0080.orders model_relativeHlawka330Band0Box0080.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0080.orders model_relativeHlawka330Band0Box0080.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0080.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0080_0_valid
    · exact cap_relativeHlawka330Band0Box0080_1_valid
    · exact cap_relativeHlawka330Band0Box0080_2_valid
    · exact cap_relativeHlawka330Band0Box0080_3_valid
    · exact cap_relativeHlawka330Band0Box0080_4_valid
    · exact cap_relativeHlawka330Band0Box0080_5_valid
    · exact cap_relativeHlawka330Band0Box0080_6_valid
    · exact cap_relativeHlawka330Band0Box0080_7_valid
    · exact cap_relativeHlawka330Band0Box0080_8_valid
    · exact cap_relativeHlawka330Band0Box0080_9_valid
    · exact cap_relativeHlawka330Band0Box0080_10_valid
    · exact cap_relativeHlawka330Band0Box0080_11_valid
    · exact cap_relativeHlawka330Band0Box0080_12_valid
    · exact cap_relativeHlawka330Band0Box0080_13_valid
    · exact cap_relativeHlawka330Band0Box0080_14_valid
    · exact cap_relativeHlawka330Band0Box0080_15_valid
    · exact cap_relativeHlawka330Band0Box0080_16_valid
  have hExtra : model_relativeHlawka330Band0Box0080.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0080.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0080,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0080.signs i (model_relativeHlawka330Band0Box0080.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0080 p (33/10 : ℝ) (53/16:ℚ) (53/37:ℚ) supportGridRelative53d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative53d16n64,support_relativeHlawka330Band0Box0080,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0080 valid_relativeHlawka330Band0Box0080
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(53/16 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0080 p ha hb X h he ht

#print axioms solution
