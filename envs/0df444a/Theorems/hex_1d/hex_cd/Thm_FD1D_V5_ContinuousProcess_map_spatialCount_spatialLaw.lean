-- Prove2me | Theorems.hex_1d.hex_cd.Thm_FD1D_V5_ContinuousProcess_map_spatialCount_spatialLaw
-- name    : FD1D.V5.ContinuousProcess.map_spatialCount_spatialLaw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:44:30.34201+00:00
-- url     : https://prove2.me/theorems/1dcde969-e8df-4c2f-a16e-3c6dafaecda8
-- title:
--   Continuous Process: map spatial Count spatial Law
-- statement:
--   Every continuous spatial marginal has exactly the finite count-chain law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L385-L402
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L385-L402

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

theorem FD1D.V5.ContinuousProcess.map_spatialCount_spatialLaw
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    Measure.map (spatialCount L) (spatialLaw (L := L) a fallback t) =
      ((Dynamics.kernel
        (L := L) (m := m) a ha hm).iterate t
          (refreshedLaw L m)).toMeasure := by sorry
