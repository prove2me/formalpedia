-- Prove2me | Theorems.hex_01.hex_2e.Thm_SquareMaximality_Rectangle_SharpTrapezoid_integral_logNorm_circle_sub_exp
-- name    : SquareMaximality.Rectangle.SharpTrapezoid.integral_logNorm_circle_sub_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:07:27.90529+00:00
-- url     : https://prove2.me/theorems/012e9243-b10d-52cd-8688-fd27e14ee049
-- title:
--   Sharp Trapezoid: integral log Norm circle sub exp
-- statement:
--   Jensen's circle-average theorem specialized to a positive real point
--   outside the unit circle.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L256-L276
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L256-L276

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

theorem SquareMaximality.Rectangle.SharpTrapezoid.integral_logNorm_circle_sub_exp {z : ℝ} (hz : 0 < z) :
    (∫ φ in (0 : ℝ)..2 * Real.pi,
        Real.log ‖circleMap 0 1 φ - (Real.exp z : ℂ)‖) =
      2 * Real.pi * z := by sorry
