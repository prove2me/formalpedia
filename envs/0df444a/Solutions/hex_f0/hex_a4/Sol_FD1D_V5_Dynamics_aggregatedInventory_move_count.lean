-- Prove2me | solution 1 for FD1D.V5.Dynamics.aggregatedInventory_move_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:03:22.123246+00:00
-- url     : https://prove2.me/submissions/bd799c55-0ada-4cb3-afb0-2349fdbe803f

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_ca.hex_f4.Thm_FD1D_HierarchicalDynamics_aggregatedInventory_move_count


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (x : InventoryState (DyadicNode L) m)
    {deleted arrived : DyadicNode L} (hdeleted : 0 < x.1 deleted)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    (aggregatedInventory
        (InventoryState.move x deleted arrived)).count d v =
      updateCount ((aggregatedInventory x).count d v)
        (FD1D.HierarchicalDynamics.inBlock
          (leafBlock hdL v) deleted)
        (FD1D.HierarchicalDynamics.inBlock
          (leafBlock hdL v) arrived) :=
  FD1D.HierarchicalDynamics.aggregatedInventory_move_count
    x hdeleted hdL v
end FD1D.V5.Dynamics
