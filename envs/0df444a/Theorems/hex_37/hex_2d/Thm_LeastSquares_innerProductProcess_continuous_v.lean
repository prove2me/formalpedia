-- Prove2me | Theorems.hex_37.hex_2d.Thm_LeastSquares_innerProductProcess_continuous_v
-- name    : LeastSquares.innerProductProcess_continuous_v
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:49:10.884164+00:00
-- url     : https://prove2.me/theorems/372da0f3-9785-5ae8-9183-7c4836fcd87b
-- title:
--   Least Squares: inner Product Process continuous v
-- statement:
--   Auxiliary: innerProductProcess is Lipschitz continuous in v for fixed w
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L877-L882
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean#L877-L882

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

theorem LeastSquares.innerProductProcess_continuous_v (n : ℕ) (w : Fin n → ℝ) :
    Continuous (fun v : EmpiricalSpace n => innerProductProcess n v w) := by sorry
