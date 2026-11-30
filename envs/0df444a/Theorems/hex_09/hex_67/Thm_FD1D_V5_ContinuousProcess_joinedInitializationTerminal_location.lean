-- Prove2me | Theorems.hex_09.hex_67.Thm_FD1D_V5_ContinuousProcess_joinedInitializationTerminal_location
-- name    : FD1D.V5.ContinuousProcess.joinedInitializationTerminal_location
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:44:26.25313+00:00
-- url     : https://prove2.me/theorems/0967ddca-ed06-5fad-b91f-3caef36a7c6e
-- title:
--   Continuous Process: joined Initialization Terminal location
-- statement:
--   Every terminal initialized coordinate is the corresponding time-zero path coordinate.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L75-L79
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L75-L79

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

theorem FD1D.V5.ContinuousProcess.joinedInitializationTerminal_location
    (initial : RefreshSupply L m)
    (path : ℕ → ProcessState m) (j : Fin m) :
    (joinedInitializationTerminal initial path).location j = (path 0).1 j := by sorry
