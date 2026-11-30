-- Prove2me | solution 1 for GaussianMeasure.integral_linear_stdGaussianPi_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:40.574132+00:00
-- url     : https://prove2.me/submissions/9aabfa0e-b3dc-49d4-8ff8-1bca2188b3b4

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_75.hex_e1.Thm_GaussianMeasure_integrable_eval_stdGaussianPi
import Theorems.hex_27.hex_05.Thm_GaussianMeasure_integral_eval_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (a : Fin n → ℝ) :
    ∫ w, ∑ i, a i * w i ∂(stdGaussianPi n) = 0 := by
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_eval_stdGaussianPi, mul_zero, Finset.sum_const_zero]
  · intro i _
    exact Integrable.const_mul (integrable_eval_stdGaussianPi i) (a i)
end GaussianMeasure
