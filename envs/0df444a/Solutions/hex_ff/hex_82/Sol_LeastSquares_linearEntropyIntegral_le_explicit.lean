-- Prove2me | solution 1 for LeastSquares.linearEntropyIntegral_le_explicit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:41:47.004428+00:00
-- url     : https://prove2.me/submissions/105d3fa0-c79a-4db7-ac5f-c71cc3bd17b7

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
import Theorems.hex_c0.hex_8a.Thm_LeastSquares_dudleyIntegrand_linearLocalizedBall_le
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_2c.hex_0f.Thm_integrableOn_sqrt_neg_log
import Theorems.hex_ce.hex_f6.Thm_log_one_plus_two_delta_div_eps_bound
import Theorems.hex_de.hex_aa.Thm_measurable_sqrt_d_log_one_plus_c_div
import Theorems.hex_e4.hex_2f.Thm_sqrt_add_le
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply
attribute [local simp] LeastSquares.empiricalToEuclidean_euclideanToEmpirical
attribute [local simp] LeastSquares.euclideanToEmpirical_empiricalToEuclidean



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ D : ℝ} (hδ : 0 < δ) (hDδ : D ≤ 2 * δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    linearEntropyIntegral n d δ D x ≤
    ∫ ε in Set.Ioc 0 D, Real.sqrt (d * Real.log (1 + 2 * δ / ε)) := by
  unfold linearEntropyIntegral entropyIntegral entropyIntegralENNReal
  -- Bound the integrand pointwise (for a.e. ε in (0, D])
  have hbound : ∀ ε ∈ Set.Ioc (0 : ℝ) D,
      dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
      ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := fun ε hε =>
    dudleyIntegrand_linearLocalizedBall_le hn hd x hε.1 hδ hinj
  -- The explicit integrand is nonnegative
  have hnn : ∀ ε ∈ Set.Ioc (0 : ℝ) D, 0 ≤ Real.sqrt (d * Real.log (1 + 2 * δ / ε)) := by
    intro ε hε
    exact Real.sqrt_nonneg _
  -- Measurability of the explicit bound function
  have hmeas : Measurable (fun ε : ℝ => ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε)))) := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.sqrt
    apply Measurable.mul measurable_const
    apply Real.measurable_log.comp
    apply Measurable.add measurable_const
    apply Measurable.div measurable_const measurable_id
  -- Use lintegral_mono to bound the LHS
  have hmono : ∫⁻ ε in Set.Ioc (0 : ℝ) D, dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
      ∫⁻ ε in Set.Ioc (0 : ℝ) D, ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := by
    apply MeasureTheory.setLIntegral_mono hmeas
    intro ε hε
    exact hbound ε hε
  -- The integrability of the explicit bound on (0, D]
  -- This follows from the fact that √(log(1+c/ε)) is integrable near 0 (Gamma function argument)
  -- and continuous away from 0
  have hint : MeasureTheory.IntegrableOn
      (fun ε => Real.sqrt (d * Real.log (1 + 2 * δ / ε))) (Set.Ioc 0 D) := by
    -- Split into two parts: (0, min D 1] and (min D 1, D]
    -- On the compact part away from 0, the function is continuous hence integrable
    -- Near 0, we bound by √d * (√(log 3) + √(-log ε)) which is integrable
    by_cases hD1 : D ≤ 1
    · -- Case D ≤ 1: bound by integrable function on (0, 1)
      apply MeasureTheory.IntegrableOn.mono_set _ (Set.Ioc_subset_Ioc_right hD1)
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      -- Pointwise bound: √(d * log(1 + 2δ/ε)) ≤ √d * (√(log(1+2δ)) + √(-log ε))
      have h_pointwise : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          Real.sqrt (d * Real.log (1 + 2 * δ / ε)) ≤
          Real.sqrt d * (Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log ε)) := by
        intro ε ⟨hε_pos, hε_lt⟩
        have h_log_bound := log_one_plus_two_delta_div_eps_bound hδ hε_pos hε_lt
        have h_log12δ_nonneg : 0 ≤ Real.log (1 + 2 * δ) := Real.log_nonneg (by linarith)
        have h_neglog_nonneg : 0 ≤ -Real.log ε := by
          rw [neg_nonneg]; exact Real.log_nonpos (le_of_lt hε_pos) (le_of_lt hε_lt)
        calc Real.sqrt (d * Real.log (1 + 2 * δ / ε))
            ≤ Real.sqrt (d * (Real.log (1 + 2 * δ) - Real.log ε)) := by
              apply Real.sqrt_le_sqrt
              apply mul_le_mul_of_nonneg_left h_log_bound (Nat.cast_nonneg d)
            _ = Real.sqrt (d * (Real.log (1 + 2 * δ) + (-Real.log ε))) := by ring_nf
            _ ≤ Real.sqrt (d * Real.log (1 + 2 * δ)) + Real.sqrt (d * (-Real.log ε)) := by
              rw [mul_add]
              exact sqrt_add_le (by positivity) (by positivity)
            _ = Real.sqrt d * Real.sqrt (Real.log (1 + 2 * δ)) +
                Real.sqrt d * Real.sqrt (-Real.log ε) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_mul (Nat.cast_nonneg d)]
            _ = Real.sqrt d * (Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log ε)) := by ring
      -- Establish integrability of the bounding function
      have h_Ioo_finite : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
      have h_const_int : MeasureTheory.IntegrableOn
          (fun _ : ℝ => Real.sqrt d * Real.sqrt (Real.log (1 + 2 * δ)))
          (Set.Ioo (0 : ℝ) 1) volume :=
        MeasureTheory.integrableOn_const h_Ioo_finite
      have h_sqrt_int : MeasureTheory.IntegrableOn
          (fun ε => Real.sqrt d * Real.sqrt (-Real.log ε)) (Set.Ioo (0 : ℝ) 1) volume := by
        apply MeasureTheory.Integrable.const_mul
        exact integrableOn_sqrt_neg_log
      have h_rhs_int : MeasureTheory.IntegrableOn
          (fun ε => Real.sqrt d * (Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log ε)))
          (Set.Ioo (0 : ℝ) 1) volume := by
        simp_rw [mul_add]
        exact MeasureTheory.Integrable.add h_const_int h_sqrt_int
      apply MeasureTheory.Integrable.mono' h_rhs_int
      · exact (measurable_sqrt_d_log_one_plus_c_div d (2 * δ)).aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with ε hε
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact h_pointwise ε hε
    · -- Case D > 1: split into (0, 1] and [1, D]
      push Not at hD1
      rw [← Set.Ioc_union_Ioc_eq_Ioc (by linarith : (0 : ℝ) ≤ 1) (le_of_lt hD1)]
      apply MeasureTheory.IntegrableOn.union
      · -- Integrable on (0, 1]: same argument as above
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        -- Pointwise bound: √(d * log(1 + 2δ/ε)) ≤ √d * (√(log(1+2δ)) + √(-log ε))
        have h_pointwise : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
            Real.sqrt (d * Real.log (1 + 2 * δ / ε)) ≤
            Real.sqrt d * (Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log ε)) := by
          intro ε ⟨hε_pos, hε_lt⟩
          have h_log_bound := log_one_plus_two_delta_div_eps_bound hδ hε_pos hε_lt
          have h_log12δ_nonneg : 0 ≤ Real.log (1 + 2 * δ) := Real.log_nonneg (by linarith)
          have h_neglog_nonneg : 0 ≤ -Real.log ε := by
            rw [neg_nonneg]; exact Real.log_nonpos (le_of_lt hε_pos) (le_of_lt hε_lt)
          calc Real.sqrt (d * Real.log (1 + 2 * δ / ε))
              ≤ Real.sqrt (d * (Real.log (1 + 2 * δ) - Real.log ε)) := by
                apply Real.sqrt_le_sqrt
                apply mul_le_mul_of_nonneg_left h_log_bound (Nat.cast_nonneg d)
              _ = Real.sqrt (d * (Real.log (1 + 2 * δ) + (-Real.log ε))) := by ring_nf
              _ ≤ Real.sqrt (d * Real.log (1 + 2 * δ)) + Real.sqrt (d * (-Real.log ε)) := by
                rw [mul_add]
                exact sqrt_add_le (by positivity) (by positivity)
              _ = Real.sqrt d * Real.sqrt (Real.log (1 + 2 * δ)) +
                  Real.sqrt d * Real.sqrt (-Real.log ε) := by
                rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_mul (Nat.cast_nonneg d)]
              _ = Real.sqrt d * (Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log ε)) := by ring
        -- Establish integrability of the bounding function
        have h_Ioo_finite : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
        have h_const_int : MeasureTheory.IntegrableOn
            (fun _ : ℝ => Real.sqrt d * Real.sqrt (Real.log (1 + 2 * δ)))
            (Set.Ioo (0 : ℝ) 1) volume :=
          MeasureTheory.integrableOn_const h_Ioo_finite
        have h_sqrt_int : MeasureTheory.IntegrableOn
            (fun ε => Real.sqrt d * Real.sqrt (-Real.log ε)) (Set.Ioo (0 : ℝ) 1) volume := by
          apply MeasureTheory.Integrable.const_mul
          exact integrableOn_sqrt_neg_log
        have h_rhs_int : MeasureTheory.IntegrableOn
            (fun ε => Real.sqrt d * (Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log ε)))
            (Set.Ioo (0 : ℝ) 1) volume := by
          simp_rw [mul_add]
          exact MeasureTheory.Integrable.add h_const_int h_sqrt_int
        apply MeasureTheory.Integrable.mono' h_rhs_int
        · exact (measurable_sqrt_d_log_one_plus_c_div d (2 * δ)).aestronglyMeasurable
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with ε hε
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact h_pointwise ε hε
      · -- Integrable on (1, D]: continuous on compact [1, D] implies integrable on Ioc 1 D
        apply MeasureTheory.IntegrableOn.mono_set
        · -- Show continuous on [1, D] hence integrable on [1, D]
          have hcont_1D : ContinuousOn (fun ε : ℝ => Real.sqrt (d * Real.log (1 + 2 * δ / ε)))
              (Set.Icc 1 D) := by
            apply ContinuousOn.sqrt
            apply ContinuousOn.mul continuousOn_const
            apply Real.continuousOn_log.comp
            · apply ContinuousOn.add continuousOn_const
              apply ContinuousOn.div continuousOn_const continuousOn_id
              intro ε hε
              have h1 : 1 ≤ ε := hε.1
              simp only [id, ne_eq]
              linarith
            · intro ε hε
              have h1 : 1 ≤ ε := hε.1
              have h2 : 0 < 2 * δ / ε := by positivity
              simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
              linarith
          exact hcont_1D.integrableOn_Icc
        · exact Set.Ioc_subset_Icc_self
  -- Convert ENNReal.toReal of lintegral
  apply ENNReal.toReal_le_of_le_ofReal
  · apply MeasureTheory.setIntegral_nonneg measurableSet_Ioc
    intro ε hε
    exact hnn ε hε
  calc (∫⁻ ε in Set.Ioc (0 : ℝ) D, dudleyIntegrand ε (linearLocalizedBallImage n d δ x))
      ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) D, ENNReal.ofReal (Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := hmono
    _ = ENNReal.ofReal (∫ ε in Set.Ioc (0 : ℝ) D, Real.sqrt (d * Real.log (1 + 2 * δ / ε))) := by
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
        · exact hint
        · apply MeasureTheory.ae_of_all
          intro ε
          exact Real.sqrt_nonneg _
end LeastSquares
