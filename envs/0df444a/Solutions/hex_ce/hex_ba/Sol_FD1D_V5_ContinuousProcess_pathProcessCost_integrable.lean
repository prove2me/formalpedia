-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.pathProcessCost_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:27:44.807791+00:00
-- url     : https://prove2.me/submissions/9c666399-1a0a-4540-91a1-96251e9c2d42

import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
import Theorems.hex_92.hex_29.Thm_FD1D_V5_ContinuousProcess_processCost_le_one
import Theorems.hex_65.hex_94.Thm_FD1D_V5_ContinuousProcess_processCost_measurable
import Theorems.hex_93.hex_c1.Thm_FD1D_V5_ContinuousProcess_processCost_nonneg


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (a : ℝ) (fallback : Fin m) (t : ℕ) :
    Integrable
      (fun path : ℕ → ProcessState m =>
        processCost L a fallback (path t))
      (trajectoryLaw (L := L) a fallback) := by
  apply Integrable.of_bound
    ((processCost_measurable L a fallback).comp
      (measurable_pi_apply t)).aestronglyMeasurable 1
  filter_upwards with path
  change |processCost L a fallback (path t)| ≤ 1
  rw [abs_of_nonneg
    (processCost_nonneg L a fallback (path t))]
  exact processCost_le_one L a fallback (path t)
end FD1D.V5.ContinuousProcess
