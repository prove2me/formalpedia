-- Prove2me | Theorems.hex_17.hex_b9.Thm_FD1D_V5_ContinuousProcess_spatialKernel_apply
-- name    : FD1D.V5.ContinuousProcess.spatialKernel_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:40:08.068575+00:00
-- url     : https://prove2.me/theorems/17b941c6-db25-5dea-ba59-ea35e0f5b16b
-- title:
--   Continuous Process: spatial Kernel apply
-- statement:
--   The row of `spatialKernel` is the pushforward of one independent noise pair.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L314-L326
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L314-L326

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

theorem FD1D.V5.ContinuousProcess.spatialKernel_apply
    (a : ℝ) (fallback : Fin m) (s : SpatialState m) :
    spatialKernel (L := L) a fallback s =
      Measure.map (spatialStep L a fallback s) noiseLaw := by sorry
