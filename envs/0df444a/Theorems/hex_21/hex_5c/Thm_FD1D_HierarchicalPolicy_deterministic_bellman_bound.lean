-- Prove2me | Theorems.hex_21.hex_5c.Thm_FD1D_HierarchicalPolicy_deterministic_bellman_bound
-- name    : FD1D.HierarchicalPolicy.deterministic_bellman_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:39.757836+00:00
-- url     : https://prove2.me/theorems/215c1b84-52d2-408a-8ea1-18017b792543
-- title:
--   Hierarchical Policy: deterministic bellman bound
-- statement:
--   Equation (9) specialized to the concrete hierarchical policy.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L804-L816
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L804-L816

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Theorems.hex_4e.hex_d3.Thm_FD1D_deterministic_bellman_bound

set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}

theorem FD1D.HierarchicalPolicy.deterministic_bellman_bound
    (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) :
    FD1D.bellmanDrift L a (inventory I) (deletionMass I a) ≥
      a * (FD1D.hazardEnergy (hazard I a) L / 100 -
        103 / (300 * (m : ℝ) ^ 2)) := by sorry
