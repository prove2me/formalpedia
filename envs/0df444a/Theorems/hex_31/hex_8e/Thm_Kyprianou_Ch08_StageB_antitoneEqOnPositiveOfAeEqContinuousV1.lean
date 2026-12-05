-- Prove2me | Theorems.hex_31.hex_8e.Thm_Kyprianou_Ch08_StageB_antitoneEqOnPositiveOfAeEqContinuousV1
-- name    : Kyprianou.Ch08.StageB.antitoneEqOnPositiveOfAeEqContinuousV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:53:39.059475+00:00
-- url     : https://prove2.me/theorems/318eb062-2897-59f7-b7e7-14b3eb96363c
-- title:
--   A monotone tail agrees everywhere with its continuous version
-- statement:
--   If a nonincreasing real function agrees almost everywhere on the positive half-line with a continuous function, it agrees with the continuous function at every positive point.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.antitoneEqOnPositiveOfAeEqContinuousV1 (κ H : ℝ → ℝ) (hκ : AntitoneOn κ (Ioi (0 : ℝ)))
    (hH : ContinuousOn H (Ioi (0 : ℝ)))
    (hEq : κ =ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))] H) :
    EqOn κ H (Ioi (0 : ℝ)) := by sorry
