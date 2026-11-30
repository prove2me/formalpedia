-- Prove2me | Theorems.hex_16.hex_20.Thm_LeastSquares_isENet_empiricalToEuclidean_image
-- name    : LeastSquares.isENet_empiricalToEuclidean_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:57:15.515125+00:00
-- url     : https://prove2.me/theorems/16207e5d-1415-5176-b399-2fa1d37ace7d
-- title:
--   Least Squares: is ENet empirical To Euclidean image
-- statement:
--   Scaling property: for any s > 0, an s-net in EmpiricalSpace induces an (s√n)-net in EuclideanSpace
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L186-L202
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L186-L202

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.isENet_empiricalToEuclidean_image (hn : 0 < n)
    {t : Finset (EmpiricalSpace n)} {s : ℝ} {S : Set (EmpiricalSpace n)}
    (hnet : IsENet t s S) :
    IsENet (t.image (empiricalToEuclidean n))
           (s * Real.sqrt n)
           (empiricalToEuclidean n '' S) := by sorry
