-- Prove2me | Theorems.hex_0b.hex_b9.Thm_LeastSquares_empiricalDist_nonneg
-- name    : LeastSquares.empiricalDist_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:13:55.24118+00:00
-- url     : https://prove2.me/theorems/0bb955e8-325d-5fb5-9578-a804e69f5b8c
-- title:
--   Least Squares: empirical Dist nonneg
-- statement:
--   Empirical distance is non-negative
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L71-L73
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L71-L73

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.empiricalDist_nonneg (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) :
    0 ≤ empiricalDist n x g₁ g₂ := by sorry
