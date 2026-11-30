-- Prove2me | Theorems.hex_03.hex_86.Thm_FD1D_HierarchicalPolicy_local_hazard_inequality
-- name    : FD1D.HierarchicalPolicy.local_hazard_inequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:56:53.920056+00:00
-- url     : https://prove2.me/theorems/03868584-9e13-5d2c-9306-64fb76476b39
-- title:
--   Hierarchical Policy: local hazard inequality
-- statement:
--   The local inequality whose tree sum is the hazard-energy bound.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L450-L466
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L450-L466

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}

theorem FD1D.HierarchicalPolicy.local_hazard_inequality
    (I : AggregatedInventory L m) {a : ℝ} (ha : 0 < a)
    (d : ℕ) (hdL : d < L) (v : DyadicNode d) :
    (imbalance I a d v) ^ 2 ≤
      2 * a ^ 2 *
        (childAverage (fun d v => (hazard I a d v) ^ 2) d v -
          (hazard I a d v) ^ 2) := by sorry
