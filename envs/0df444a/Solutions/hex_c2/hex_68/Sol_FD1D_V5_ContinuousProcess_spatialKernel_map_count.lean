-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.spatialKernel_map_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:27:28.445946+00:00
-- url     : https://prove2.me/submissions/c05534d5-5370-4c72-807b-e5bcd0416214

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_fb.hex_fe.Thm_FD1D_V5_ContinuousProcess_map_spatialCount_spatialStep
import Theorems.hex_17.hex_b9.Thm_FD1D_V5_ContinuousProcess_spatialKernel_apply
import Theorems.hex_e4.hex_1a.Thm_FD1D_V5_spatialCount_measurable


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) :
    (spatialKernel (L := L) a fallback).map (spatialCount L) =
      (Dynamics.kernel
        (L := L) (m := m) a ha hm).toKernel.comap
          (spatialCount L) (spatialCount_measurable L) := by
  apply Kernel.ext
  intro s
  rw [Kernel.map_apply _ (spatialCount_measurable L)]
  rw [Kernel.comap_apply]
  rw [spatialKernel_apply]
  exact map_spatialCount_spatialStep a ha hm fallback s
end FD1D.V5.ContinuousProcess
