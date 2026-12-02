-- Prove2me | solution 1 for BOLDSelect.Balance.cramer_sampleMean_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:02:59.69016+00:00
-- url     : https://prove2.me/submissions/b4cf5d5b-fac7-4bd2-a238-3b962f0cb19e

import Theorems.hex_ad.hex_c5.Thm_BOLDSelect_Balance_iid_tilt_change_of_measure
import Theorems.hex_19.hex_7a.Thm_BOLDSelect_Balance_tilted_sampleMean_concentration

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : l ∈ interior (integrableExpSet id F)) (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    ENNReal.ofReal (Real.exp (-(m * (l * deriv (cgf id F) l + |l| * δ - cgf id F l)))) *
        (1 - ENNReal.ofReal (iteratedDeriv 2 (cgf id F) l / (m * δ ^ 2))) ≤
      (Measure.pi fun _ : Fin m => F) {y | |(∑ i, y i) / m - deriv (cgf id F) l| < δ} := by
  have hint : Integrable (fun w => Real.exp (l * w)) F := by
    have h := interior_subset (s := integrableExpSet id F) hl
    exact h
  have : IsProbabilityMeasure (F.tilted (fun w => l * w)) := isProbabilityMeasure_tilted hint
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set v := deriv (cgf id F) l with hv
  set c := ∫ w, Real.exp (l * w) ∂F with hc
  have hc0 : 0 < c := integral_exp_pos hint
  have hcgf : cgf id F l = Real.log c := by
    simp [cgf, mgf, hc]
  set A : Set (Fin m → ℝ) := {y | |(∑ i, y i) / m - v| < δ} with hA
  have hAm : MeasurableSet A := by
    rw [hA]; exact measurableSet_lt (by fun_prop) measurable_const
  set Q := Measure.pi fun _ : Fin m => F.tilted (fun w => l * w) with hQ
  -- density bound on A
  have hdens : ∀ y ∈ A, ENNReal.ofReal (Real.exp (-(m * (l * v + |l| * δ - cgf id F l)))) ≤
      ENNReal.ofReal (c ^ m * Real.exp (-(l * ∑ i, y i))) := by
    intro y hy
    refine ENNReal.ofReal_le_ofReal ?_
    have hy' : |(∑ i, y i) / m - v| < δ := hy
    have hkey : l * ∑ i, y i ≤ m * (l * v + |l| * δ) := by
      have h1 : l * ((∑ i, y i) / m - v) ≤ |l| * δ := by
        calc l * ((∑ i, y i) / m - v) ≤ |l * ((∑ i, y i) / m - v)| := le_abs_self _
          _ = |l| * |(∑ i, y i) / m - v| := abs_mul _ _
          _ ≤ |l| * δ := mul_le_mul_of_nonneg_left hy'.le (abs_nonneg _)
      have h2 : l * ∑ i, y i = m * (l * v + l * ((∑ i, y i) / m - v)) := by
        field_simp; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left (by linarith) hm'.le
    have hcm : c ^ m = Real.exp (m * cgf id F l) := by
      rw [hcgf, ← Real.log_pow, Real.exp_log (pow_pos hc0 m)]
    rw [hcm, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hlow : ENNReal.ofReal (Real.exp (-(m * (l * v + |l| * δ - cgf id F l)))) * Q A ≤
      (Measure.pi fun _ : Fin m => F) A := by
    rw [iid_tilt_change_of_measure F l hint m, withDensity_apply _ hAm, ← hQ,
      ← setLIntegral_const]
    exact setLIntegral_mono' hAm hdens
  have hQA : 1 - ENNReal.ofReal (iteratedDeriv 2 (cgf id F) l / (m * δ ^ 2)) ≤ Q A := by
    have hcompl : Q Aᶜ ≤ ENNReal.ofReal (iteratedDeriv 2 (cgf id F) l / (m * δ ^ 2)) := by
      have h := tilted_sampleMean_concentration F l hl m hm δ hδ
      refine le_trans (measure_mono ?_) h
      intro y hy
      simp only [hA, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hy
      exact hy
    calc 1 - ENNReal.ofReal (iteratedDeriv 2 (cgf id F) l / (m * δ ^ 2))
        ≤ 1 - Q Aᶜ := tsub_le_tsub_left hcompl 1
      _ = Q A := by
          rw [← prob_compl_eq_one_sub hAm.compl, compl_compl]
  exact le_trans (mul_le_mul_right hQA _) hlow


