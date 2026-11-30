-- Prove2me | Theorems.hex_1d.hex_de.Thm_LeastSquares_localizedBall_smul_mem
-- name    : LeastSquares.localizedBall_smul_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:02.151441+00:00
-- url     : https://prove2.me/theorems/1ddec9d2-3fa7-5a34-a22a-51affde6d5ca
-- title:
--   Least Squares: localized Ball smul mem
-- statement:
--   Scaling maps localized ball B_n(t) into B_n(δ)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L111-L122
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L111-L122

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.localizedBall_smul_mem {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {x : Fin n → X} {h : X → ℝ} {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t)
    (hh : h ∈ localizedBall H t x) :
    (δ / t) • h ∈ localizedBall H δ x := by sorry
