-- Prove2me | Theorems.hex_17.hex_2d.Thm_FD1D_V5_ContinuousProcess_sum_joinedInitializationStepCost
-- name    : FD1D.V5.ContinuousProcess.sum_joinedInitializationStepCost
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:47:04.319336+00:00
-- url     : https://prove2.me/theorems/172de820-87d1-55bc-b1f6-3afc2c5f5aea
-- title:
--   Continuous Process: sum joined Initialization Step Cost
-- statement:
--   The joined path's initialization costs sum to the explicit initialization cost.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L154-L159
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L154-L159

import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.sum_joinedInitializationStepCost
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (path : ℕ → ProcessState m) :
    ∑ j, joinedInitializationStepCost initial demand path j =
      initializationMatchingCost initial demand := by sorry
