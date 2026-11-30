-- Prove2me | Theorems.hex_27.hex_72.Thm_FD1D_V5_ContinuousProcess_trajectoryExpectedSquaredCostFromState_eq_spatial
-- name    : FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCostFromState_eq_spatial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:34:22.859172+00:00
-- url     : https://prove2.me/theorems/2772a9b3-72a1-5835-8eff-1456674b15e9
-- title:
--   Continuous Process: trajectory Expected Squared Cost From State eq spatial
-- statement:
--   Fixed-state trajectory cost equals its spatial configured-cost integral.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L423-L432
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L423-L432

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCostFromState_eq_spatial
    (s₀ : SpatialState m) (a : ℝ) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    trajectoryExpectedSquaredCostFromState (L := L) s₀ a hm fallback t =
      ∫ s : SpatialState m,
        Dynamics.actualConfigurationSquaredCost
          a hm (toConfiguration L s)
          ∂spatialLawFromState (L := L) s₀ a fallback t := by sorry
