-- Prove2me | Theorems.hex_40.hex_f8.Thm_Kyprianou_Ch08_StageB_actualGOUExitStoppingTimeV1
-- name    : Kyprianou.Ch08.StageB.actualGOUExitStoppingTimeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:43:34.092535+00:00
-- url     : https://prove2.me/theorems/40f8be68-92ce-59e0-9e61-0969c5e793bb
-- title:
--   The actual strict generalized OU exit is a stopping time
-- statement:
--   The strict upper exit of the actual generalized Ornstein–Uhlenbeck process is a stopping time in its given completed natural filtration, and its paths are almost surely right-continuous.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.actualGOUExitStoppingTimeV1 (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : GOUInput Ω P) (y a : ℝ) :
    MeasureTheory.IsStoppingTime M.filtration (GOUExit M y a) ∧
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => GOUPath M y s w) (Ici t) t) := by sorry
