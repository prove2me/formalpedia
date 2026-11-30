-- Prove2me | Theorems.hex_1a.hex_1b.Thm_FD1D_V5_ContinuousProcess_expected_cost_le_sqrt_expected_squared_cost
-- name    : FD1D.V5.ContinuousProcess.expected_cost_le_sqrt_expected_squared_cost
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:01:44.281262+00:00
-- url     : https://prove2.me/theorems/1a1bcd0f-db68-56dc-b3f3-ea21dcb95eae
-- title:
--   Continuous Process: expected cost le sqrt expected squared cost
-- statement:
--   Cauchy--Schwarz converts the concrete one-period second moment into an
--   upper bound for its expected distance.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TrajectoryBounds.lean#L15-L55
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TrajectoryBounds.lean#L15-L55

import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.ContinuousProcess
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory Topology
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.expected_cost_le_sqrt_expected_squared_cost
    (a : ℝ) (hm : 0 < m) (fallback : Fin m) (t : ℕ) :
    trajectoryExpectedCost (L := L) a hm fallback t ≤
      Real.sqrt (trajectoryExpectedSquaredCost (L := L) a hm fallback t) := by sorry
