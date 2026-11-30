-- Prove2me | Theorems.hex_28.hex_0d.Thm_FD1D_V5_ContinuousProcess_map_selectedIndex_volume
-- name    : FD1D.V5.ContinuousProcess.map_selectedIndex_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:14:25.101909+00:00
-- url     : https://prove2.me/theorems/280dbda7-ed9e-5796-8811-01fcffb13985
-- title:
--   Continuous Process: map selected Index volume
-- statement:
--   A continuous uniform coordinate has the finite selected-index law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L50-L71
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L50-L71

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.map_selectedIndex_volume
    (q : DyadicMass L) (hq : q.IsProbability) :
    Measure.map (fun u : unitInterval => q.selectedIndex (u : ℝ)) volume =
      (q.selectedIndexLaw hq).toMeasure := by sorry
