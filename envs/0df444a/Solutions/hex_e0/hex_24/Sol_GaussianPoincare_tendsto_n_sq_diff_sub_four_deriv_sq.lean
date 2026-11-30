-- Prove2me | solution 1 for GaussianPoincare.tendsto_n_sq_diff_sub_four_deriv_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:24:34.56797+00:00
-- url     : https://prove2.me/submissions/772300ff-7d10-4f9b-8e87-4c6cfbc79e8f

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_f0.hex_2d.Thm_GaussianPoincare_tendsto_sqrt_atTop
import Theorems.hex_4a.hex_3e.Thm_GaussianPoincare_rescaledDiff_bounded
import Theorems.hex_cc.hex_7b.Thm_GaussianPoincare_sq_rescaledDiff_sub_sq_deriv_bound
import Theorems.hex_2a.hex_69.Thm_GaussianPoincare_integral_n_sq_diff_eq_four_sq_rescaledDiff
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_f2.hex_ba.Thm_EfronSteinApp_coord_values_ae
import Theorems.hex_9c.hex_0c.Thm_EfronSteinApp_integrable_sq_of_bounded
import Theorems.hex_76.hex_4c.Thm_EfronSteinApp_measurable_rademacherSumProd
import Theorems.hex_8b.hex_8e.Thm_TaylorBound_firstDerivBound_nonneg
import Theorems.hex_bf.hex_5d.Thm_TaylorBound_integrable_deriv_sq


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n : ℕ => (↑(n + 1) : ℝ) *
        ∫ x, (f (aPlusProd (n + 1) 0 x) - f (aMinusProd (n + 1) 0 x))^2
          ∂rademacherProductMeasure (n + 1) -
      4 * ∫ x, (deriv f (rademacherSumProd (n + 1) x))^2 ∂rademacherProductMeasure (n + 1))
    atTop (𝓝 0) := by
  let K := secondDerivBound f hf
  let C' := firstDerivBound f hf
  have hC'_nonneg := firstDerivBound_nonneg hf
  -- The bound is 16KC'/√(n+1) which tends to 0 (4 from inside integral bound × 4 from outside)
  have hbound : Tendsto (fun n : ℕ => 16 * K * C' / Real.sqrt (↑(n + 1) : ℝ)) atTop (𝓝 0) := by
    have hsqrt_tendsto : Tendsto (fun n : ℕ => (Real.sqrt (↑(n + 1) : ℝ))⁻¹) atTop (𝓝 0) := by
      have h' : Tendsto (fun n : ℕ => (↑(n + 1) : ℝ)) atTop atTop := by
        simp only [Nat.cast_add, Nat.cast_one]
        exact Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp h')
    have h16KC' : Tendsto (fun n : ℕ => 16 * K * C' * (Real.sqrt (↑(n + 1) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using hsqrt_tendsto.const_mul (16 * K * C')
    simp_rw [div_eq_mul_inv]
    exact h16KC'
  apply squeeze_zero_norm _ hbound
  intro n
  rw [Real.norm_eq_abs]
  -- Rewrite using rescaledDiff
  have heq : (↑(n + 1) : ℝ) * ∫ x, (f (aPlusProd (n + 1) 0 x) - f (aMinusProd (n + 1) 0 x))^2
        ∂rademacherProductMeasure (n + 1) =
      4 * ∫ x, (rescaledDiff (n + 1) f x)^2 ∂rademacherProductMeasure (n + 1) :=
    integral_n_sq_diff_eq_four_sq_rescaledDiff hf (n + 1)
  rw [heq]
  -- Now bound |4 * ∫ g² - 4 * ∫ (f'(S))²| = 4 * |∫ (g² - (f'(S))²)|
  have hint_diff : Integrable (fun x => (rescaledDiff (n + 1) f x)^2 -
      (deriv f (rademacherSumProd (n + 1) x))^2) (rademacherProductMeasure (n + 1)) := by
    apply Integrable.sub
    · -- rescaledDiff² is integrable (bounded by C'²)
      apply integrable_sq_of_bounded (C := C')
      · unfold rescaledDiff
        apply AEStronglyMeasurable.mul aestronglyMeasurable_const
        apply AEStronglyMeasurable.sub
        · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
            ((measurable_rademacherSumProd (n + 1)).add
              ((measurable_const.sub (measurable_pi_apply 0)).div measurable_const)).aemeasurable
        · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
            ((measurable_rademacherSumProd (n + 1)).sub
              ((measurable_const.add (measurable_pi_apply 0)).div measurable_const)).aemeasurable
      · exact hC'_nonneg
      · filter_upwards with x
        exact rescaledDiff_bounded hf (n + 1) x
    · -- (f'(S))² is integrable
      exact integrable_deriv_sq (n + 1) hf
  calc |4 * ∫ x, (rescaledDiff (n + 1) f x)^2 ∂rademacherProductMeasure (n + 1) -
        4 * ∫ x, (deriv f (rademacherSumProd (n + 1) x))^2 ∂rademacherProductMeasure (n + 1)|
      = |4 * (∫ x, (rescaledDiff (n + 1) f x)^2 ∂rademacherProductMeasure (n + 1) -
          ∫ x, (deriv f (rademacherSumProd (n + 1) x))^2 ∂rademacherProductMeasure (n + 1))| := by
          ring_nf
    _ = 4 * |∫ x, ((rescaledDiff (n + 1) f x)^2 - (deriv f (rademacherSumProd (n + 1) x))^2)
          ∂rademacherProductMeasure (n + 1)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (4 : ℝ) ≥ 0)]
          congr 1
          rw [← MeasureTheory.integral_sub]
          · apply integrable_sq_of_bounded (C := C')
            · unfold rescaledDiff
              apply AEStronglyMeasurable.mul aestronglyMeasurable_const
              apply AEStronglyMeasurable.sub
              · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
                  ((measurable_rademacherSumProd (n + 1)).add
                    ((measurable_const.sub (measurable_pi_apply 0)).div measurable_const)).aemeasurable
              · exact hf.continuous.aestronglyMeasurable.comp_aemeasurable
                  ((measurable_rademacherSumProd (n + 1)).sub
                    ((measurable_const.add (measurable_pi_apply 0)).div measurable_const)).aemeasurable
            · exact hC'_nonneg
            · filter_upwards with x
              exact rescaledDiff_bounded hf (n + 1) x
          · exact integrable_deriv_sq (n + 1) hf
    _ ≤ 4 * ∫ x, |((rescaledDiff (n + 1) f x)^2 - (deriv f (rademacherSumProd (n + 1) x))^2)|
          ∂rademacherProductMeasure (n + 1) := by
          apply mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
    _ ≤ 4 * ∫ _, (4 * K * C' / Real.sqrt (↑(n + 1) : ℝ)) ∂rademacherProductMeasure (n + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply integral_mono_ae
          · exact hint_diff.abs
          · exact integrable_const _
          · filter_upwards [coord_values_ae (n + 1) 0] with x hx
            exact sq_rescaledDiff_sub_sq_deriv_bound hf (n + 1) x hx
    _ = 16 * K * C' / Real.sqrt (↑(n + 1) : ℝ) := by simp; ring
end GaussianPoincare
