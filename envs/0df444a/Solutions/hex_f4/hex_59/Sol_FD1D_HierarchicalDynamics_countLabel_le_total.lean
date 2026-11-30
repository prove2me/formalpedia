-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.countLabel_le_total
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:49:42.426498+00:00
-- url     : https://prove2.me/submissions/559d1240-52fd-44a7-9ccb-dd01b09081f9

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_8b.hex_7d.Thm_FD1D_AggregatedInventory_level_count_eq


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    countLabel x d v ≤ m := by
  have hsum := (aggregatedInventory x).level_count_eq hdL
  have hle := Finset.single_le_sum
    (fun w _ => Nat.zero_le ((aggregatedInventory x).count d w))
    (Finset.mem_univ v)
  change (aggregatedInventory x).count d v ≤ m
  omega
end FD1D.HierarchicalDynamics
