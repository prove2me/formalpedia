-- Prove2me | Theorems.hex_27.hex_c9.Thm_LeastSquares_localizedBall_diam
-- name    : LeastSquares.localizedBall_diam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:44:18.171127+00:00
-- url     : https://prove2.me/theorems/27c9b44a-47b8-553d-bbd4-6563acd73515
-- title:
--   Least Squares: localized Ball diam
-- statement:
--   **Lemma 5.1 (Metric.diam version)**: The diameter of the image of a localized ball
--   under empiricalMetricImage is at most 2δ.
--
--   This upgrades localizedBall_diam_bound from a pointwise bound to a Metric.diam statement.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L181-L193
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L181-L193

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

theorem LeastSquares.localizedBall_diam (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (hδ : 0 ≤ δ) (x : Fin n → X) :
    Metric.diam (empiricalMetricImage n x '' localizedBall H δ x) ≤ 2 * δ := by sorry
