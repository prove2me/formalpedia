-- Prove2me | Theorems.hex_12.hex_a9.Thm_FD1D_V5_ContinuousProcess_map_spatialCount_initialSpatialLaw
-- name    : FD1D.V5.ContinuousProcess.map_spatialCount_initialSpatialLaw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:15:07.075139+00:00
-- url     : https://prove2.me/theorems/12a9a115-db5b-5070-badd-e00efcc36fac
-- title:
--   Continuous Process: map spatial Count initial Spatial Law
-- statement:
--   The refreshed continuous inventory projects to the existing refreshed count law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L162-L180
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L162-L180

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

theorem FD1D.V5.ContinuousProcess.map_spatialCount_initialSpatialLaw (L m : ℕ) :
    Measure.map (spatialCount L) (initialSpatialLaw m) =
      (refreshedLaw L m).toMeasure := by sorry
