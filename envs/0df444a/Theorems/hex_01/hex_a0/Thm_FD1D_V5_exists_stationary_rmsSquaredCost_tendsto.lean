-- Prove2me | Theorems.hex_01.hex_a0.Thm_FD1D_V5_exists_stationary_rmsSquaredCost_tendsto
-- name    : FD1D.V5.exists_stationary_rmsSquaredCost_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:46:44.743692+00:00
-- url     : https://prove2.me/theorems/01a07f4c-367b-5f71-93b5-7bb9fa102a85
-- title:
--   V5: exists stationary rms Squared Cost tendsto
-- statement:
--   The V5 construction uses the exists stationary rms Squared Cost tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean#L336-L356
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean#L336-L356

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_18.hex_63.Def_FD1D_V5_Parameters
import Definitions.hex_05.hex_2d.Def_FD1D_FiniteConvergence
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter
open MeasureTheory
open scoped BigOperators Topology
variable {L m : ℕ}

theorem FD1D.V5.exists_stationary_rmsSquaredCost_tendsto
    {m : ℕ} (hm : 1 ≤ m)
    (mu0 : FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m)) :
    ∃ pi : FiniteLaw
        (InventoryState (DyadicNode (treeDepth m)) m),
      (parameterizedKernel m hm).IsStationary pi ∧
      Tendsto (rmsSquaredCostExpectation m hm mu0) atTop
        (nhds (Real.sqrt
          (pi.expect (parameterizedSquaredCostEnvelope m)))) ∧
      Real.sqrt (pi.expect (parameterizedSquaredCostEnvelope m)) ≤
        (17 / 2) * (parameterA m : ℝ) / (m : ℝ) := by sorry
