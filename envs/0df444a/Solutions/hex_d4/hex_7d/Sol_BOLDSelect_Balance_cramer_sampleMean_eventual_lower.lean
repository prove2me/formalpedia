-- Prove2me | solution 1 for BOLDSelect.Balance.cramer_sampleMean_eventual_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:06:02.870581+00:00
-- url     : https://prove2.me/submissions/e63b0d67-e3af-4ee3-a851-68867a695075

import Theorems.hex_f5.hex_65.Thm_BOLDSelect_Balance_cramer_sampleMean_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : l ∈ interior (integrableExpSet id F)) (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(m * (l * deriv (cgf id F) l - cgf id F l + |l| * δ + ε)))) ≤
        (Measure.pi fun _ : Fin m => F) {y | |(∑ i, y i) / m - deriv (cgf id F) l| < δ} := by
  set K := iteratedDeriv 2 (cgf id F) l with hK
  have h1 : ∀ᶠ m : ℕ in atTop, (K / δ ^ 2) / (m : ℝ) < 1 / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat (K / δ ^ 2)).eventually
      (gt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ m : ℕ in atTop, Real.log 2 / ε ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_gt_atTop 0] with m hm1 hm2 hm0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hcr := cramer_sampleMean_lower_bound F l hl m hm0 δ hδ
  refine le_trans ?_ hcr
  set a := l * deriv (cgf id F) l + |l| * δ - cgf id F l with ha
  have hsplit : Real.exp (-(m * (l * deriv (cgf id F) l - cgf id F l + |l| * δ + ε))) =
      Real.exp (-(m * a)) * Real.exp (-(m * ε)) := by
    rw [← Real.exp_add]; congr 1; rw [ha]; ring
  have hexp : Real.exp (-(m * ε)) ≤ 1 / 2 := by
    have : Real.log 2 ≤ m * ε := by
      have := (div_le_iff₀ hε).mp hm2; linarith
    calc Real.exp (-(m * ε)) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hr : ENNReal.ofReal (K / (m * δ ^ 2)) ≤ ENNReal.ofReal (1 / 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have : K / (m * δ ^ 2) = (K / δ ^ 2) / m := by field_simp
    rw [this]; exact hm1.le
  have hhalf : ENNReal.ofReal (1 / 2) ≤ 1 - ENNReal.ofReal (K / (m * δ ^ 2)) := by
    refine ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ?_
    calc ENNReal.ofReal (K / (m * δ ^ 2)) + ENNReal.ofReal (1 / 2)
        ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := add_le_add hr le_rfl
      _ = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [hsplit, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal hexp).trans hhalf) _


