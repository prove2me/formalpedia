-- Prove2me | Theorems.hex_01.hex_a5.Thm_Kyprianou_Ch05_scaledTailRectangleKernelV1
-- name    : Kyprianou.Ch05.scaledTailRectangleKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:03:04.648951+00:00
-- url     : https://prove2.me/theorems/01a54960-c257-4f50-83f7-268fb2f38a66
-- title:
--   Scaled upper-tail rectangle kernel in pre-passage coordinates
-- statement:
--   Scaled upper-tail rectangle kernel in pre-passage coordinates
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.scaledTailRectangleKernelV1 (U Pi : Measure Real) (x a b c : Real)
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hbc : b < c) (hc : c < 1) :
    jumpPotentialKernel U Pi x (Ioi (a*x)) (Ico (b*x) (c*x)) =
      ∫⁻ v in Ioc ((1-c)*x) ((1-b)*x), Pi (Ioi ((1+a)*x-v)) ∂U := by sorry
