-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.imbalance_swapNodeWithGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:48:03.838051+00:00
-- url     : https://prove2.me/submissions/9312de1e-057f-423c-96e8-db56ff27b1dc

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_56.hex_1a.Thm_FD1D_V5_TreeSymmetry_imbalance_swapNode

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m) (a : ℝ) :
    TreePolicy.imbalance
        (Dynamics.aggregatedInventory
          (inventorySwapWithGap v r hlevel x)) a d v =
      -TreePolicy.imbalance (Dynamics.aggregatedInventory x) a d v := by
  subst L
  exact imbalance_swapNode v x a
end FD1D.V5.TreeSymmetry
