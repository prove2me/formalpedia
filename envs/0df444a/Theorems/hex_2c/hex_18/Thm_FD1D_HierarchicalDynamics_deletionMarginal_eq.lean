-- Prove2me | Theorems.hex_2c.hex_18.Thm_FD1D_HierarchicalDynamics_deletionMarginal_eq
-- name    : FD1D.HierarchicalDynamics.deletionMarginal_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:35:44.203688+00:00
-- url     : https://prove2.me/theorems/2c18f854-1a43-49b3-a3da-e9d3eb4364b4
-- title:
--   Hierarchical Dynamics: deletion Marginal eq
-- statement:
--   The Hierarchical Dynamics construction uses the deletion Marginal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L295-L309
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L295-L309

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.deletionMarginal_eq
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    deletionMarginal a ha hm x hdL v =
      HierarchicalPolicy.deletionMass
        (aggregatedInventory x) a d v := by sorry
