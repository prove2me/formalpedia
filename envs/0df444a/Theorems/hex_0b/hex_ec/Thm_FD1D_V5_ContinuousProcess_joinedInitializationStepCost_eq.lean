-- Prove2me | Theorems.hex_0b.hex_ec.Thm_FD1D_V5_ContinuousProcess_joinedInitializationStepCost_eq
-- name    : FD1D.V5.ContinuousProcess.joinedInitializationStepCost_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:46:26.298182+00:00
-- url     : https://prove2.me/theorems/0bec5c00-e435-5777-afd6-cc92469ada6c
-- title:
--   Continuous Process: joined Initialization Step Cost eq
-- statement:
--   The joined scheduled match removes the still-unrefreshed original label.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L143-L150
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L143-L150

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

theorem FD1D.V5.ContinuousProcess.joinedInitializationStepCost_eq
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (path : ℕ → ProcessState m) (j : Fin m) :
    joinedInitializationStepCost initial demand path j =
      |demand j - initial.location j| := by sorry
