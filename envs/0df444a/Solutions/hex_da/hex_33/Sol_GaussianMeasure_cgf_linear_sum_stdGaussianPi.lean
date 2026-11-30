-- Prove2me | solution 1 for GaussianMeasure.cgf_linear_sum_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:38.693363+00:00
-- url     : https://prove2.me/submissions/09f4af02-a4c5-4696-8662-33756a071832

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_2f.hex_6f.Thm_GaussianMeasure_measurable_mul_eval
import Theorems.hex_29.hex_54.Thm_GaussianMeasure_cgf_mul_eval_stdGaussianPi
import Theorems.hex_a3.hex_07.Thm_GaussianMeasure_iIndepFun_mul_eval_stdGaussianPi
import Theorems.hex_a5.hex_b9.Thm_GaussianMeasure_integrable_exp_mul_mul_eval_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (a : Fin n → ℝ) (t : ℝ) :
    cgf (fun w : Fin n → ℝ => ∑ i, a i * w i) (stdGaussianPi n) t =
      ∑ i : Fin n, (t * a i)^2 / 2 := by
  -- Rewrite as sum of independent random variables
  have h_eq : (fun w : Fin n → ℝ => ∑ i, a i * w i) =
      (∑ i : Fin n, fun w => a i * w i) := by
    ext w
    simp only [Finset.sum_apply]
  rw [h_eq]
  -- Apply iIndepFun.cgf_sum
  have h_indep := iIndepFun_mul_eval_stdGaussianPi a
  have h_meas : ∀ i : Fin n, Measurable (fun w : Fin n → ℝ => a i * w i) :=
    fun i => measurable_mul_eval a i
  have h_int : ∀ i ∈ Finset.univ, Integrable (fun w => exp (t * (a i * w i))) (stdGaussianPi n) :=
    fun i _ => integrable_exp_mul_mul_eval_stdGaussianPi (a i) i t
  rw [h_indep.cgf_sum h_meas h_int]
  -- Now sum the individual CGFs
  apply Finset.sum_congr rfl
  intro i _
  exact cgf_mul_eval_stdGaussianPi (a i) i t
end GaussianMeasure
