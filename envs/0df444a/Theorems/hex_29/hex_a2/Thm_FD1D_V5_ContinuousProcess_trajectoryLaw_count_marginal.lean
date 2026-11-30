-- Prove2me | Theorems.hex_29.hex_a2.Thm_FD1D_V5_ContinuousProcess_trajectoryLaw_count_marginal
-- name    : FD1D.V5.ContinuousProcess.trajectoryLaw_count_marginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:40:54.178821+00:00
-- url     : https://prove2.me/theorems/29a2f21e-4a2d-5cef-b765-22afb1d9dfce
-- title:
--   Continuous Process: trajectory Law count marginal
-- statement:
--   The count at every path coordinate has the existing finite-chain law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L553-L582
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L553-L582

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

theorem FD1D.V5.ContinuousProcess.trajectoryLaw_count_marginal
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    Measure.map
        (fun path : ℕ → ProcessState m =>
          spatialCount L (path t).1)
        (trajectoryLaw (L := L) a fallback) =
      ((Dynamics.kernel
        (L := L) (m := m) a ha hm).iterate t
          (refreshedLaw L m)).toMeasure := by sorry
