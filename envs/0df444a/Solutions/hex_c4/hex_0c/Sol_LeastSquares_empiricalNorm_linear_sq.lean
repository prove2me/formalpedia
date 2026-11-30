-- Prove2me | solution 1 for LeastSquares.empiricalNorm_linear_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:17:57.693942+00:00
-- url     : https://prove2.me/submissions/8040458b-6fae-4c47-bed9-730f0d11cf44

import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_8e.hex_1b.Thm_LeastSquares_empiricalNorm_sq
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    (empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)))^2 =
    (n : ℝ)⁻¹ * ‖designMatrixMul x θ‖^2 := by
  rw [empiricalNorm_sq n _]
  unfold designMatrixMul
  rw [EuclideanSpace.norm_sq_eq]
  congr 1
  apply sum_congr rfl
  intro i _
  have h := WithLp.equiv_symm_apply_ofLp 2 (Fin n → ℝ) (fun i => @inner ℝ _ _ θ (x i))
  simp only [Real.norm_eq_abs, sq_abs, congrFun h i]
end LeastSquares
