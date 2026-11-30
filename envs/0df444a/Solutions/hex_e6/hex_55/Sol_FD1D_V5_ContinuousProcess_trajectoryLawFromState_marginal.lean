-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.trajectoryLawFromState_marginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:49:39.223549+00:00
-- url     : https://prove2.me/submissions/631c38d2-f616-4c4a-8e63-05336d3932cd

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Theorems.hex_70.hex_b6.Thm_FD1D_V5_ContinuousProcess_trajectoryLawFrom_marginal

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (s₀ : SpatialState m) (a : ℝ) (fallback : Fin m) (t : ℕ) :
    Measure.map (fun path : ℕ → ProcessState m => path t)
        (trajectoryLawFromState (L := L) s₀ a fallback) =
      processLawFromState (L := L) s₀ a fallback t := by
  exact trajectoryLawFrom_marginal (Measure.dirac s₀) a fallback t
end FD1D.V5.ContinuousProcess
