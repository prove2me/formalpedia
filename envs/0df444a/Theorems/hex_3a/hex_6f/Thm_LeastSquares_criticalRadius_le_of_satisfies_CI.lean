-- Prove2me | Theorems.hex_3a.hex_6f.Thm_LeastSquares_criticalRadius_le_of_satisfies_CI
-- name    : LeastSquares.criticalRadius_le_of_satisfies_CI
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:16:39.920848+00:00
-- url     : https://prove2.me/theorems/3a6f4871-5041-5b11-b664-cc3a76858c5c
-- title:
--   Least Squares: critical Radius le of satisfies CI
-- statement:
--   The Least Squares construction uses the critical Radius le of satisfies CI property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L58-L62
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/CriticalRadius.lean#L58-L62

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.criticalRadius_le_of_satisfies_CI {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X}
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_CI : satisfiesCriticalInequality n σ δ H x) :
    criticalRadius n σ H x ≤ δ := by sorry
