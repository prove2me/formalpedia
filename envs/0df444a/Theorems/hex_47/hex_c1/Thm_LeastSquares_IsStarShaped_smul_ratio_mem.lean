-- Prove2me | Theorems.hex_47.hex_c1.Thm_LeastSquares_IsStarShaped_smul_ratio_mem
-- name    : LeastSquares.IsStarShaped.smul_ratio_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:33:52.847735+00:00
-- url     : https://prove2.me/theorems/47c1293e-4cdd-5427-a4e3-006a87d09395
-- title:
--   Is Star Shaped: smul ratio mem
-- statement:
--   For star-shaped H, h ∈ H, and 0 < δ ≤ t: (δ/t) • h ∈ H
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L95-L98
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L95-L98

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.IsStarShaped.smul_ratio_mem {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {h : X → ℝ} (hh : h ∈ H) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t) :
    (δ / t) • h ∈ H := by sorry
