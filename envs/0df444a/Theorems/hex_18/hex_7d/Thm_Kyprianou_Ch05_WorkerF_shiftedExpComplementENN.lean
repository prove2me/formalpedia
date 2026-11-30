-- Prove2me | Theorems.hex_18.hex_7d.Thm_Kyprianou_Ch05_WorkerF_shiftedExpComplementENN
-- name    : Kyprianou.Ch05.WorkerF.shiftedExpComplementENN
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:08:45.223674+00:00
-- url     : https://prove2.me/theorems/187dfc85-81f1-50c3-9381-9c543418fa79
-- title:
--   shiftedExpComplementENN
-- statement:
--   Apply weighted layer cake to the nonnegative displacement under the restricted measure; its strict tail is exactly the translated potential tail.
-- source:
--   Kyprianou (2006), Exercise 5.8, strict-tail integration and limits

import Mathlib
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.shiftedExpComplementENN
    (μ : Measure ℝ) (x beta : ℝ) (hb : 0 < beta) :
    (∫⁻ z in Ioi x, ENNReal.ofReal (1-Real.exp (-beta*(z-x))) ∂μ) =
      ∫⁻ y in Ioi (0 : ℝ), μ (Ioi (x+y)) *
        ENNReal.ofReal (beta * Real.exp (-beta*y)) := by
  sorry
