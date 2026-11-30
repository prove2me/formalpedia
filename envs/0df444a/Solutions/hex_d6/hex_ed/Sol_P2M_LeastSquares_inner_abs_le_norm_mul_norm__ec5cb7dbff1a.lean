-- Prove2me | solution 1 for P2M_LeastSquares_inner_abs_le_norm_mul_norm__ec5cb7dbff1a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:14:37.589127+00:00
-- url     : https://prove2.me/submissions/ed1e9c21-c0f8-4632-95d6-d66e32b11dfa

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (a b : Fin n → ℝ) :
    |∑ i, a i * b i| ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
  -- Use Real.sum_mul_le_sqrt_mul_sqrt for the upper bound
  have h_upper : ∑ i : Fin n, a i * b i ≤ √(∑ i, a i ^ 2) * √(∑ i, b i ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  -- For the lower bound, apply to (-a) and b: ∑(-a)b ≤ √(∑a²) * √(∑b²)
  have h_neg : ∑ i : Fin n, (-a i) * b i ≤ √(∑ i, (-a i) ^ 2) * √(∑ i, b i ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -a i) b
  -- Simplify: ∑(-a)b = -∑ab and (-a)² = a²
  have h_sum_neg : ∑ i : Fin n, (-a i) * b i = -∑ i, a i * b i := by
    simp only [neg_mul, Finset.sum_neg_distrib]
  have h_sq_neg : ∑ i : Fin n, (-a i) ^ 2 = ∑ i, a i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [h_sum_neg, h_sq_neg] at h_neg
  -- Combine: -(∑ab) ≤ √... means -√... ≤ ∑ab
  rw [abs_le]
  constructor
  · linarith [mul_nonneg (Real.sqrt_nonneg (∑ i : Fin n, a i ^ 2)) (Real.sqrt_nonneg (∑ i : Fin n, b i ^ 2))]
  · exact h_upper
end LeastSquares
