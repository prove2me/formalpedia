-- Prove2me | Theorems.hex_31.hex_a3.Thm_LeastSquares_empiricalProcess_smul
-- name    : LeastSquares.empiricalProcess_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:14:13.706155+00:00
-- url     : https://prove2.me/theorems/31a38c5a-789e-599d-81ed-55465348a1e0
-- title:
--   Least Squares: empirical Process smul
-- statement:
--   Empirical process is linear under scalar multiplication of the function
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L289-L296
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L289-L296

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

theorem LeastSquares.empiricalProcess_smul (n : ℕ) (x : Fin n → X) (α : ℝ) (g : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x (α • g) w = α * empiricalProcess n x g w := by sorry
