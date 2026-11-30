-- Prove2me | Theorems.hex_43.hex_61.Thm_FD1D_V5_ContinuousProcess_map_spatialLeaves_initialSpatialLaw
-- name    : FD1D.V5.ContinuousProcess.map_spatialLeaves_initialSpatialLaw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:23:15.671258+00:00
-- url     : https://prove2.me/theorems/43611977-e094-5608-9e28-7c96b5bae328
-- title:
--   Continuous Process: map spatial Leaves initial Spatial Law
-- statement:
--   The leaf assignment obtained from iid continuous coordinates is uniform.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L120-L159
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L120-L159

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

theorem FD1D.V5.ContinuousProcess.map_spatialLeaves_initialSpatialLaw (L m : ℕ) :
    Measure.map (spatialLeaves L) (initialSpatialLaw m) =
      (FiniteLaw.uniform : FiniteLaw (DyadicAssignment L m)).toMeasure := by sorry
