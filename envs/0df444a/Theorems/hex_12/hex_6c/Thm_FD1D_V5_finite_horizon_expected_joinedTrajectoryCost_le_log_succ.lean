-- Prove2me | Theorems.hex_12.hex_6c.Thm_FD1D_V5_finite_horizon_expected_joinedTrajectoryCost_le_log_succ
-- name    : FD1D.V5.finite_horizon_expected_joinedTrajectoryCost_le_log_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:51:14.739131+00:00
-- url     : https://prove2.me/theorems/126c6415-e284-5a3b-a320-3639fe71cf4f
-- title:
--   V5: finite horizon expected joined Trajectory Cost le log succ
-- statement:
--   Natural-log form of manuscript part (ii).  The scheduled replacement phase
--   is joined pathwise to the same post-refresh trajectory.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Main.lean#L75-L106
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Main.lean#L75-L106

import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
import Definitions.hex_a9.hex_00.Def_FD1D_V5_Complexity
import Definitions.hex_85.hex_58.Def_FD1D_V5_Main
set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology

theorem FD1D.V5.finite_horizon_expected_joinedTrajectoryCost_le_log_succ
    {m N : ℕ} (hm : 2 ≤ m) (hN : 2 * m ^ 2 ≤ N)
    (initial : RefreshSupply (treeDepth m) m)
    (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Set.Icc (0 : ℝ) 1) :
    (∫ path : ℕ → ContinuousProcess.ProcessState m,
        ContinuousProcess.joinedTrajectoryAverageCost initial demand
          (parameterA m : ℝ) (by omega) N path
          ∂ContinuousProcess.trajectoryLaw
            (L := treeDepth m) (m := m)
            (parameterA m : ℝ)
            (SupplyConfiguration.canonicalFallback (by omega))) ≤
      universalConstant * Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by sorry
