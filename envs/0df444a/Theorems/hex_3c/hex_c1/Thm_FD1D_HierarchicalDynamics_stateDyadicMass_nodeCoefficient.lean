-- Prove2me | Theorems.hex_3c.hex_c1.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_nodeCoefficient
-- name    : FD1D.HierarchicalDynamics.stateDyadicMass_nodeCoefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:00:27.155357+00:00
-- url     : https://prove2.me/theorems/3cc151b9-d3f8-5eb6-b9e3-22689d99e7e6
-- title:
--   Hierarchical Dynamics: state Dyadic Mass node Coefficient
-- statement:
--   Every canonical Haar coefficient of the concrete mass tree is exactly
--   the policy imbalance at the same depth and node.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L324-L336
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/ConcreteTransport.lean#L324-L336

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

theorem FD1D.HierarchicalDynamics.stateDyadicMass_nodeCoefficient
    (a : ℝ) (ha : 0 < a)
    (x : InventoryState (DyadicNode L) m)
    (i : CompleteHaarNode L) :
    (stateDyadicMass a x).nodeCoefficient i =
      HierarchicalPolicy.imbalance (aggregatedInventory x) a
        i.1.val i.2 := by sorry
