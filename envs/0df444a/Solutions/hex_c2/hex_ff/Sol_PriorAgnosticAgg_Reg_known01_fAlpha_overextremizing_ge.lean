-- Prove2me | solution 1 for PriorAgnosticAgg.Reg_known01_fAlpha_overextremizing_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:34:24.052292+00:00
-- url     : https://prove2.me/submissions/e467bf89-b4a6-47d6-ac1d-51725380bf6d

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

theorem binRegret_fAlpha_overextremizing_known_ge (α : ℝ) (hα : 1 ≤ α) :
    (3817/100000 : ℝ) ≤ binRegret (fAlpha α) 0 1 (11/13) 0 (9/14) 0 (9/14) := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  have h11 : fAlpha α 1 1 = 1 := by unfold fAlpha; norm_num
  have h12 : fAlpha α 1 (55/83) = 1 := by unfold fAlpha; norm_num
  have h21 : fAlpha α (55/83) 1 = 1 := by unfold fAlpha; norm_num
  rw [h11, h12, h21, fA_gen α (55/83) (55/83) (784/3025) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have p : (784/3025:ℝ) ^ α ≤ 784/3025 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (x := (784/3025:ℝ)) (by norm_num) (by norm_num) hα
  have q : 0 ≤ (784/3025:ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  have f1 : 3025/3809 ≤ 1 / (1 + (784/3025:ℝ) ^ α) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have e1 := lb_above f1 (by norm_num : (275/667:ℝ) ≤ 3025/3809)
  have num : (3817/100000:ℝ) ≤ 667/2548 * (3025/3809 - 275/667) ^ 2 := by norm_num
  nlinarith

theorem Reg_known01_fAlpha_overextremizing_ge :
    (((3817/100000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Ici (1:ℝ), Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  refine le_iInf₂ fun α hα => ?_
  have h := binRegret_le_Reg_two.{u} (fAlpha α) 0 1 (by norm_num [IsStatePair]) (11/13) 0 (9/14)
    0 (9/14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (EReal.coe_le_coe_iff.mpr (binRegret_fAlpha_overextremizing_known_ge α hα)) (le_trans h ?_)
  unfold Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI ∧ J.θ₁ = 0 ∧ J.θ₂ = 1) =>
    ((regret (fAlpha α) J : ℝ) : EReal)) I ⟨hI.1, hI.2.1, hI.2.2.1⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (((3817/100000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Ici (1:ℝ), Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) :=
  PriorAgnosticAgg.Reg_known01_fAlpha_overextremizing_ge
