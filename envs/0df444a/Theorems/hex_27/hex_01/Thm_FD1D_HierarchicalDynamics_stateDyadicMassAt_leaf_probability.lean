-- Prove2me | Theorems.hex_27.hex_01.Thm_FD1D_HierarchicalDynamics_stateDyadicMassAt_leaf_probability
-- name    : FD1D.HierarchicalDynamics.stateDyadicMassAt_leaf_probability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:59:49.370052+00:00
-- url     : https://prove2.me/theorems/2701b0ad-25c7-49e6-9a3f-0d727732e325
-- title:
--   Hierarchical Dynamics: state Dyadic Mass At leaf probability
-- statement:
--   At remaining depth zero, the recursive leaf is the concrete deletion
--   probability of that leaf.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L87-L93
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L87-L93

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open Set MeasureTheory
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.stateDyadicMassAt_leaf_probability
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    stateDyadicMassAt a x L 0 w =
      .leaf ((deletionRule a ha hm).prob x w) := by sorry
