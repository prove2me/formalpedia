-- Prove2me | Theorems.hex_19.hex_eb.Thm_FD1D_V5_ContinuousProcess_integral_processSquaredCost_processLaw
-- name    : FD1D.V5.ContinuousProcess.integral_processSquaredCost_processLaw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:56:54.608638+00:00
-- url     : https://prove2.me/theorems/19eb6e36-6c27-5bb9-9a9d-390b798a0f11
-- title:
--   Continuous Process: integral process Squared Cost process Law
-- statement:
--   Expected joint-state squared reward equals expected configured squared
--   inventory cost.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L950-L974
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L950-L974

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

theorem FD1D.V5.ContinuousProcess.integral_processSquaredCost_processLaw
    (a : ℝ) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    (∫ z : ProcessState m,
        processSquaredCost L a
          (SupplyConfiguration.canonicalFallback hm) z
          ∂processLaw (L := L) a fallback t) =
      ∫ s : SpatialState m,
        Dynamics.actualConfigurationSquaredCost
          a hm (toConfiguration L s)
          ∂spatialLaw (L := L) a fallback t := by sorry
