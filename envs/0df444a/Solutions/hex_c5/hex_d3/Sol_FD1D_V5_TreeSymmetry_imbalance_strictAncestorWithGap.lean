-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.imbalance_strictAncestorWithGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:29:43.172157+00:00
-- url     : https://prove2.me/submissions/16ab3da9-5f42-4050-95d3-dfda77b204a5

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_67.hex_cf.Thm_FD1D_V5_TreeSymmetry_imbalance_strictAncestor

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
    (x : InventoryState (DyadicNode L) m) (a : ℝ)
    {k : ℕ} (hkd : k < d) (w : DyadicNode k) :
    TreePolicy.imbalance
        (Dynamics.aggregatedInventory
          (inventorySwapWithGap v r hlevel x)) a k w =
      TreePolicy.imbalance (Dynamics.aggregatedInventory x) a k w := by
  subst L
  exact imbalance_strictAncestor v x a hkd w
end FD1D.V5.TreeSymmetry
