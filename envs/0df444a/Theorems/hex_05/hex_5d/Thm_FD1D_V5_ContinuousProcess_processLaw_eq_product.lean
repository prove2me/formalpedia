-- Prove2me | Theorems.hex_05.hex_5d.Thm_FD1D_V5_ContinuousProcess_processLaw_eq_product
-- name    : FD1D.V5.ContinuousProcess.processLaw_eq_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:14:07.165132+00:00
-- url     : https://prove2.me/theorems/055d083d-d5b9-4668-b52d-77e5d695bb11
-- title:
--   Continuous Process: process Law eq product
-- statement:
--   At every time, current noise remains independent of the live inventory.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L512-L525
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L512-L525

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

theorem FD1D.V5.ContinuousProcess.processLaw_eq_product
    (a : ℝ) (fallback : Fin m) (t : ℕ) :
    processLaw (L := L) a fallback t =
      (spatialLaw (L := L) a fallback t).prod noiseLaw := by sorry
