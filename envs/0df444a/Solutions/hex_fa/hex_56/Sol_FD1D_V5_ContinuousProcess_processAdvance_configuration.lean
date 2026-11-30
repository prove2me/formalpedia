-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.processAdvance_configuration
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:42:31.194945+00:00
-- url     : https://prove2.me/submissions/648090c9-e7c0-4293-91d5-737dcc93801a

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_57.hex_3d.Thm_FD1D_V5_toConfiguration_spatialStep
attribute [local simp] FD1D.V5.toConfiguration_spatialStep



set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (L : ℕ) (a : ℝ) (fallback : Fin m)
    (z : ProcessState m) (fresh : Noise) :
    toConfiguration L (processAdvance L a fallback (z, fresh)).1 =
      Dynamics.actualStep a (toConfiguration L z.1) fallback
        (z.2.1 : ℝ) (z.2.2 : ℝ) z.2.2.property := by
  exact toConfiguration_spatialStep L a fallback z.1 z.2
end FD1D.V5.ContinuousProcess
