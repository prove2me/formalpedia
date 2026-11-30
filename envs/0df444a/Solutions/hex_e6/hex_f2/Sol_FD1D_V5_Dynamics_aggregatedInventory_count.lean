-- Prove2me | solution 1 for FD1D.V5.Dynamics.aggregatedInventory_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:29:47.049532+00:00
-- url     : https://prove2.me/submissions/79c0c675-d543-4ca8-a613-f0d0158fb831

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_6b.hex_e1.Thm_FD1D_HierarchicalDynamics_aggregatedInventory_count


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    (aggregatedInventory x).count d v =
      ∑ w ∈ leafBlock hdL v, x.1 w :=
  FD1D.HierarchicalDynamics.aggregatedInventory_count x hdL v
end FD1D.V5.Dynamics
