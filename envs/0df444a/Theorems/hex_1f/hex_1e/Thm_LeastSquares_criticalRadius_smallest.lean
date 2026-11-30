-- Prove2me | Theorems.hex_1f.hex_1e.Thm_LeastSquares_criticalRadius_smallest
-- name    : LeastSquares.criticalRadius_smallest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:16:41.319447+00:00
-- url     : https://prove2.me/theorems/1f1ee2a2-1c30-58e2-8ac3-07459f340a29
-- title:
--   Least Squares: critical Radius smallest
-- statement:
--   The Least Squares construction uses the critical Radius smallest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L64-L67
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L64-L67

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.criticalRadius_smallest {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X}
    {δ' : ℝ} (hδ' : δ' ∈ CriticalInequalitySet n σ H x) :
    criticalRadius n σ H x ≤ δ' := by sorry
