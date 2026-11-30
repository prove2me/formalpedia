-- Prove2me | Theorems.hex_2f.hex_f7.Thm_Kyprianou_Ch05_positiveBarrierLaplaceDilationV1
-- name    : Kyprianou.Ch05.positiveBarrierLaplaceDilationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:37:59.40174+00:00
-- url     : https://prove2.me/theorems/2ff70793-f76f-598e-8910-06ba75226f3c
-- title:
--   Dilation of the barrier Laplace integral
-- statement:
--   Dilation of the barrier Laplace integral
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.positiveBarrierLaplaceDilationV1 (F : Real → Real) (q t : Real) (ht : 0 < t) :
    (∫ x in Ioi (0 : Real), Real.exp (-q*x) * F (t*x)) =
      t⁻¹ * ∫ z in Ioi (0 : Real), Real.exp (-(q/t)*z) * F z := by sorry
