-- Prove2me | Theorems.hex_48.hex_62.Thm_Kyprianou_Ch05_WorkerF_shiftedExpComplementReal
-- name    : Kyprianou.Ch05.WorkerF.shiftedExpComplementReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:08:59.090792+00:00
-- url     : https://prove2.me/theorems/486226b4-aa5f-4bac-94ba-491ec53ff75c
-- title:
--   shiftedExpComplementReal
-- statement:
--   Convert the nonnegative layer-cake equality to real integrals, using finite measure tails.
-- source:
--   Kyprianou (2006), Exercise 5.8, strict-tail integration and limits

import Mathlib
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.shiftedExpComplementReal
    (μ : Measure ℝ) [IsFiniteMeasure μ] (x beta : ℝ) (hb : 0 < beta) :
    (∫ z in Ioi x, (1-Real.exp (-beta*(z-x))) ∂μ) =
      ∫ y in Ioi (0 : ℝ),
        beta * Real.exp (-beta*y) * (μ (Ioi (x+y))).toReal := by
  sorry
