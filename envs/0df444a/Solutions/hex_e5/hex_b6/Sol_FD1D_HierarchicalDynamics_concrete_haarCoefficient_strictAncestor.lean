-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.concrete_haarCoefficient_strictAncestor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:08:23.254942+00:00
-- url     : https://prove2.me/submissions/0ca572b3-fa67-42e2-b410-088cdb9ebddc

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Theorems.hex_3c.hex_c1.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_nodeCoefficient
import Theorems.hex_01.hex_ef.Thm_FD1D_TreeSymmetry_concrete_imbalance_strictAncestor


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    {L m : ℕ} (a : ℝ) (ha : 0 < a)
    (i j : CompleteHaarNode L) (hji : j.1.val < i.1.val)
    (x : InventoryState (DyadicNode L) m) :
    (stateDyadicMass a
        (TreeSymmetry.inventorySwap i.1.isLt i.2 x)).nodeCoefficient j =
      (stateDyadicMass a x).nodeCoefficient j := by
  rw [stateDyadicMass_nodeCoefficient a ha,
    stateDyadicMass_nodeCoefficient a ha]
  exact TreeSymmetry.concrete_imbalance_strictAncestor
    i.1.isLt i.2 x a hji j.2
end FD1D.HierarchicalDynamics
