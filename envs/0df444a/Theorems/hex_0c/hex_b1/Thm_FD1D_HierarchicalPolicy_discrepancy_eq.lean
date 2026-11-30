-- Prove2me | Theorems.hex_0c.hex_b1.Thm_FD1D_HierarchicalPolicy_discrepancy_eq
-- name    : FD1D.HierarchicalPolicy.discrepancy_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:49:01.679055+00:00
-- url     : https://prove2.me/theorems/0cb14917-30ba-41d4-b9d2-6de6cce7424d
-- title:
--   Hierarchical Policy: discrepancy eq
-- statement:
--   The Hierarchical Policy construction uses the discrepancy eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L249-L253
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L249-L253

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

theorem FD1D.HierarchicalPolicy.discrepancy_eq (I : AggregatedInventory L m) (a : ℝ)
    (d : ℕ) (v : DyadicNode d) :
    discrepancy I a d v =
      (nodeMass d v - deletionMass I a d v) / a := by sorry
