-- Prove2me | Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
-- name    : LeastSquares.EmpiricalSpace.toFun_ofFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:28:43.690945+00:00
-- url     : https://prove2.me/theorems/335c034d-2b30-531e-ae19-f1d9fde8aa74
-- title:
--   Empirical Space: to Fun of Fun
-- statement:
--   The Empirical Space construction uses the to Fun of Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L182-L182
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L182-L182

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
open LeastSquares.EmpiricalSpace

theorem LeastSquares.EmpiricalSpace.toFun_ofFun (n : ℕ) (v : Fin n → ℝ) : toFun n (ofFun n v) = v := by sorry

attribute [defeq] LeastSquares.EmpiricalSpace.toFun_ofFun
