-- Prove2me | Theorems.hex_40.hex_78.Thm_FD1D_V5_ContinuousProcess_map_joinedInitializationTerminal_countState
-- name    : FD1D.V5.ContinuousProcess.map_joinedInitializationTerminal_countState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:41:16.236684+00:00
-- url     : https://prove2.me/theorems/4078b3a6-9e62-5aed-a7fd-d1ae11ef8d14
-- title:
--   Continuous Process: map joined Initialization Terminal count State
-- statement:
--   On the joined path law, initialization terminates with the refreshed count law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L121-L131
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L121-L131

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

theorem FD1D.V5.ContinuousProcess.map_joinedInitializationTerminal_countState
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (initial : RefreshSupply L m) :
    Measure.map
        (fun path : ℕ → ProcessState m =>
          (joinedInitializationTerminal initial path).countState)
        (trajectoryLaw (L := L) a fallback) =
      (refreshedLaw L m).toMeasure := by sorry
