-- Prove2me | solution 1 for PriorAgnosticAgg.Reg_known01_fAlpha_nonextremizing_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:26:14.026263+00:00
-- url     : https://prove2.me/submissions/0f71f3f3-8f8c-48f5-958e-14355dc8423c

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two

universe u

namespace PriorAgnosticAgg

lemma fA_gen (α x y r : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hr : (1 - x) / x * ((1 - y) / y) = r) : fAlpha α x y = 1 / (1 + r ^ α) := by
  unfold fAlpha
  rw [if_neg (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith), if_neg (by rintro (h | h) <;> linarith),
    if_neg (by rintro (h | h) <;> linarith)]
  rw [← Real.mul_rpow (div_nonneg (by linarith) hx0.le) (div_nonneg (by linarith) hy0.le), hr]

lemma sqrt_cert_lb (M L : ℝ) (hM : 0 < M) (hL : 0 ≤ L) (h : L ^ 2 = M) : L ≤ M ^ (1/2:ℝ) := by
  rw [← h, show (1/2:ℝ) = ((2:ℕ):ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hL (by norm_num)]

lemma lb_below {x hi t : ℝ} (h : x ≤ hi) (hc : hi ≤ t) : (t - hi) ^ 2 ≤ (x - t) ^ 2 := by nlinarith
lemma lb_above {x lo t : ℝ} (h : lo ≤ x) (hc : t ≤ lo) : (lo - t) ^ 2 ≤ (x - t) ^ 2 := by nlinarith

theorem binRegret_fAlpha_nonextremizing_known_ge (α : ℝ) (hα : α ≤ 1/2) :
    (2289/100000 : ℝ) ≤ binRegret (fAlpha α) 0 1 (361 / 482) 1 1 (75296 / 1252955)
      (87042176 / 93453875) := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  rw [fA_gen α (361/482) (1156/1181) (3025/417316) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fA_gen α (361/482) (49/274) (27225/17689) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have h1 : (55/646:ℝ) ≤ (3025/417316:ℝ) ^ α :=
    (sqrt_cert_lb _ _ (by norm_num) (by norm_num) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα)
  have h2 : (27225/17689:ℝ) ^ α ≤ 165/133 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (27225/17689:ℝ)) (by norm_num) hα
    have e : (27225/17689:ℝ) ^ (1/2:ℝ) = 165/133 := by
      rw [show (27225/17689:ℝ) = (165/133)^2 by norm_num, show (1/2:ℝ) = ((2:ℕ):ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    linarith
  have hp1 : 0 ≤ (3025/417316:ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  have hp2 : 0 ≤ (27225/17689:ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  have f1 : 1 / (1 + (3025/417316:ℝ) ^ α) ≤ 646/701 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have f2 : 133/298 ≤ 1 / (1 + (27225/17689:ℝ) ^ α) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have e1 := lb_below f1 (by norm_num : (646/701:ℝ) ≤ 1156/1181)
  have e2 := lb_above f2 (by norm_num : (49/274:ℝ) ≤ 133/298)
  have num : (2289/100000:ℝ) ≤ 44462288 / 62388875 * (1156/1181 - 646/701) ^ 2
      + 17926587 / 62388875 * (133/298 - 49/274) ^ 2 := by norm_num
  linear_combination num + 44462288 / 62388875 * e1 + 17926587 / 62388875 * e2

theorem Reg_known01_fAlpha_nonextremizing_ge :
    (((2289/100000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Iic (1/2:ℝ), Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  refine le_iInf₂ fun α hα => ?_
  have h := binRegret_le_Reg_two.{u} (fAlpha α) 0 1 (by norm_num [IsStatePair]) (361/482) 1 1
    (75296 / 1252955) (87042176 / 93453875) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (EReal.coe_le_coe_iff.mpr (binRegret_fAlpha_nonextremizing_known_ge α hα)) (le_trans h ?_)
  unfold Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI ∧ J.θ₁ = 0 ∧ J.θ₂ = 1) =>
    ((regret (fAlpha α) J : ℝ) : EReal)) I ⟨hI.1, hI.2.1, hI.2.2.1⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (((2289/100000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Iic (1/2:ℝ), Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) :=
  PriorAgnosticAgg.Reg_known01_fAlpha_nonextremizing_ge
