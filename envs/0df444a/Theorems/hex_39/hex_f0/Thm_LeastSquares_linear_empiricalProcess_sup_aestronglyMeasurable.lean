-- Prove2me | Theorems.hex_39.hex_f0.Thm_LeastSquares_linear_empiricalProcess_sup_aestronglyMeasurable
-- name    : LeastSquares.linear_empiricalProcess_sup_aestronglyMeasurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:32.53524+00:00
-- url     : https://prove2.me/theorems/39f0f1b0-0d9d-5399-888c-c5555c07c4b3
-- title:
--   Least Squares: linear empirical Process sup aestrongly Measurable
-- statement:
--   Helper: AEStronglyMeasurable for biSup of transformed empirical process via lower semicontinuity.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EmpiricalProcess.lean#L56-L86
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EmpiricalProcess.lean#L56-L86

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set GaussianMeasure
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_empiricalProcess_sup_aestronglyMeasurable (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (transform : ℝ → ℝ) (h_transform : ∀ y, transform y ≤ |y|)
    (h_cont : Continuous transform) :
    AEStronglyMeasurable (fun w => ⨆ g ∈ localizedBall (linearPredictorClass d) δ x,
      transform (empiricalProcess n x g w)) (stdGaussianPi n) := by sorry
