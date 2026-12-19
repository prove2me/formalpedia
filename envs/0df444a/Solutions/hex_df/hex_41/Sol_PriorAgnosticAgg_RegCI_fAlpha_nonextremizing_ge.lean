-- Prove2me | solution 1 for PriorAgnosticAgg.RegCI_fAlpha_nonextremizing_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:24:34.664496+00:00
-- url     : https://prove2.me/submissions/21709129-a8d0-429d-9a40-2a1a2b78fa09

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

theorem binRegret_fAlpha_nonextremizing_ge (α : ℝ) (hα : α ≤ 1/2) :
    (295/10000 : ℝ) ≤ binRegret (fAlpha α) (144 / 1105) 1 (19 / 50) (1343680 / 4748983) 1
      (1343680 / 4748983) 1 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  rw [fA_gen α (169/233) (169/233) (4096/28561) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fA_gen α (169/233) (144/1105) (3844/1521) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fA_gen α (144/1105) (169/233) (3844/1521) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  -- both-high: (4096/28561)^α ≥ 64/169
  have h1 : (64/169:ℝ) ≤ (4096/28561:ℝ) ^ α :=
    (sqrt_cert_lb _ _ (by norm_num) (by norm_num) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα)
  -- mixed: (3844/1521)^α ≤ 62/39
  have h2 : (3844/1521:ℝ) ^ α ≤ 62/39 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (3844/1521:ℝ)) (by norm_num) hα
    have e : (3844/1521:ℝ) ^ (1/2:ℝ) = 62/39 := by
      rw [show (3844/1521:ℝ) = (62/39)^2 by norm_num, show (1/2:ℝ) = ((2:ℕ):ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    linarith
  have hp1 : 0 ≤ (4096/28561:ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  have hp2 : 0 ≤ (3844/1521:ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  have f1 : 1 / (1 + (4096/28561:ℝ) ^ α) ≤ 169/233 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have f2 : 39/101 ≤ 1 / (1 + (3844/1521:ℝ) ^ α) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have e1 := lb_below f1 (by norm_num : (169/233:ℝ) ≤ 739894307599/822536002319)
  have e2 := lb_above f2 (by norm_num : (144/1105:ℝ) ≤ 39/101)
  have e3 := sq_nonneg (fAlpha α (144 / 1105) (144 / 1105) - 144 / 1105)
  have num : (59/2000:ℝ) ≤ 15628184044061 / 36375547635950 * (739894307599 / 822536002319 - 169/233) ^ 2
      + 2 * (457563753504 / 3637554763595 * (39/101 - 144/1105) ^ 2) := by norm_num
  linear_combination num + 15628184044061 / 36375547635950 * e1 + 2 * (457563753504 / 3637554763595) * e2
    + 11596088521809 / 36375547635950 * e3

theorem RegCI_fAlpha_nonextremizing_ge :
    (((295/10000 : ℝ)) : EReal) ≤ ⨅ α ∈ Set.Iic (1/2:ℝ), RegCI.{u} (fAlpha α) := by
  refine le_iInf₂ fun α hα => ?_
  have h := binRegret_le_Reg_two.{u} (fAlpha α) (144/1105) 1 (by norm_num [IsStatePair]) (19/50)
    (1343680 / 4748983) 1 (1343680 / 4748983) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (EReal.coe_le_coe_iff.mpr (binRegret_fAlpha_nonextremizing_ge α hα)) (le_trans h ?_)
  unfold RegCI Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI) =>
    ((regret (fAlpha α) J : ℝ) : EReal)) I hI.1

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (((295/10000 : ℝ)) : EReal) ≤ ⨅ α ∈ Set.Iic (1/2:ℝ), RegCI.{u} (fAlpha α) :=
  PriorAgnosticAgg.RegCI_fAlpha_nonextremizing_ge
