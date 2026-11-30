-- Prove2me | Theorems.hex_31.hex_88.Thm_LeastSquares_localizedBall_isStarShaped
-- name    : LeastSquares.localizedBall_isStarShaped
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:45:04.848736+00:00
-- url     : https://prove2.me/theorems/3188534f-923e-5659-9945-cfebf83a4a6e
-- title:
--   Least Squares: localized Ball is Star Shaped
-- statement:
--   The localized ball inherits star-shapedness from the parent set
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L1118-L1139
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L1118-L1139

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

theorem LeastSquares.localizedBall_isStarShaped (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (hδ : 0 ≤ δ) (x : Fin n → X)
    (hH : IsStarShaped H) : IsStarShaped (localizedBall H δ x) := by sorry
