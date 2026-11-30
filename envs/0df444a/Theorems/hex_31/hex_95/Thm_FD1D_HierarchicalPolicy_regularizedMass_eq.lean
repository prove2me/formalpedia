-- Prove2me | Theorems.hex_31.hex_95.Thm_FD1D_HierarchicalPolicy_regularizedMass_eq
-- name    : FD1D.HierarchicalPolicy.regularizedMass_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:28.206237+00:00
-- url     : https://prove2.me/theorems/31953468-b451-4dbe-85fd-ed8d2a07cf7e
-- title:
--   Hierarchical Policy: regularized Mass eq
-- statement:
--   The Hierarchical Policy construction uses the regularized Mass eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L255-L259
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L255-L259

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

theorem FD1D.HierarchicalPolicy.regularizedMass_eq (I : AggregatedInventory L m) (a : ℝ)
    (d : ℕ) (v : DyadicNode d) :
    regularizedMass I a d v =
      nodeMass d v / (inventory I d v + a) := by sorry
