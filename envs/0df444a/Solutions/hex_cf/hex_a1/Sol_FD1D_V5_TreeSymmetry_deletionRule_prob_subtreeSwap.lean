-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.deletionRule_prob_subtreeSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:41:24.626284+00:00
-- url     : https://prove2.me/submissions/14ca381b-b9c7-4d4e-8338-fa078c6ac394

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_4a.hex_c0.Thm_FD1D_V5_TreeSymmetry_deletionMass_subtreeSwap

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreeSymmetry
theorem _root_.solution
    {d n m : ℕ} (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    (w : DyadicNode ((d + 1) + n)) :
    (Dynamics.deletionRule a ha hm).prob
        (inventoryPerm (subtreeSwap v n) x) (subtreeSwap v n w) =
      (Dynamics.deletionRule a ha hm).prob x w := by
  change
    TreePolicy.deletionMass
        (Dynamics.aggregatedInventory
          (inventoryPerm (subtreeSwap v n) x)) a ((d + 1) + n)
          (subtreeSwap v n w) =
      TreePolicy.deletionMass
        (Dynamics.aggregatedInventory x) a ((d + 1) + n) w
  exact deletionMass_subtreeSwap v x a le_rfl w
end FD1D.V5.TreeSymmetry
