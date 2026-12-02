-- Prove2me | Theorems.hex_02.hex_7f.Thm_SquareMaximality_Rectangle_SharpTrapezoid_norm_circle_sub_exp_sq
-- name    : SquareMaximality.Rectangle.SharpTrapezoid.norm_circle_sub_exp_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:07:27.946088+00:00
-- url     : https://prove2.me/theorems/027f6d52-1986-50b9-9c3d-fe6842ee70e5
-- title:
--   Sharp Trapezoid: norm circle sub exp sq
-- statement:
--   The Sharp Trapezoid construction uses the norm circle sub exp sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L278-L306
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L278-L306

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy

theorem SquareMaximality.Rectangle.SharpTrapezoid.norm_circle_sub_exp_sq (z φ : ℝ) :
    ‖circleMap 0 1 φ - (Real.exp z : ℂ)‖ ^ 2 =
      2 * Real.exp z * (Real.cosh z - Real.cos φ) := by sorry
