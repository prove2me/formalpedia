-- Prove2me | Theorems.hex_05.hex_d3.Thm_FD1D_V5_ContinuousProcess_trajectoryRMSCostFromState_le_envelope
-- name    : FD1D.V5.ContinuousProcess.trajectoryRMSCostFromState_le_envelope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:03:25.557134+00:00
-- url     : https://prove2.me/theorems/05d3fa54-af0a-5708-afe0-6e67bf7a0d76
-- title:
--   Continuous Process: trajectory RMSCost From State le envelope
-- statement:
--   The Continuous Process construction uses the trajectory RMSCost From State le envelope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TrajectoryBounds.lean#L88-L101
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TrajectoryBounds.lean#L88-L101

import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.ContinuousProcess
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory Topology
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.trajectoryRMSCostFromState_le_envelope
    {m : ℕ} (hm : 1 ≤ m) (s₀ : SpatialState m) (t : ℕ) :
    trajectoryRMSCostFromState m hm s₀ t ≤
      rmsSquaredCostExpectation m hm
        (FiniteLaw.dirac (spatialCount (treeDepth m) s₀)) t := by sorry
