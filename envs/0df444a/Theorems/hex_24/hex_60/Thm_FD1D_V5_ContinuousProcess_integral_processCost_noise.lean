-- Prove2me | Theorems.hex_24.hex_60.Thm_FD1D_V5_ContinuousProcess_integral_processCost_noise
-- name    : FD1D.V5.ContinuousProcess.integral_processCost_noise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:54:42.864109+00:00
-- url     : https://prove2.me/theorems/2460c35f-e5d2-505b-8e69-8ee23f9a2b7b
-- title:
--   Continuous Process: integral process Cost noise
-- statement:
--   Integrating a fixed inventory over its current noise gives its actual configured cost.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L717-L759
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L717-L759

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

theorem FD1D.V5.ContinuousProcess.integral_processCost_noise
    (L : ℕ) (a : ℝ) (fallback : Fin m) (s : SpatialState m) :
    ∫ z : Noise, processCost L a fallback (s, z) ∂noiseLaw =
      (toConfiguration L s).expectedActualDistance
        (Dynamics.stateDyadicMass a (spatialCount L s))
        fallback := by sorry
