-- Prove2me | Theorems.hex_0f.hex_be.Thm_LeastSquares_linear_empiricalProcess_sup_integrable_of_transform
-- name    : LeastSquares.linear_empiricalProcess_sup_integrable_of_transform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:28.512371+00:00
-- url     : https://prove2.me/theorems/0fbeac18-7f70-577e-844b-01457f63de0e
-- title:
--   Least Squares: linear empirical Process sup integrable of transform
-- statement:
--   Helper: Integrability of biSup of transformed empirical process when transform(0)=0 and transform(y)≤|y|.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EmpiricalProcess.lean#L89-L130
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EmpiricalProcess.lean#L89-L130

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set GaussianMeasure
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_empiricalProcess_sup_integrable_of_transform (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (transform : ℝ → ℝ) (h_transform_zero : transform 0 = 0) (h_transform_le : ∀ y, transform y ≤ |y|)
    (h_cont : Continuous transform) :
    Integrable (fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x,
      transform (empiricalProcess n x g w)) (stdGaussianPi n) := by sorry
