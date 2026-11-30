-- Prove2me | solution 1 for FD1D.TreeSymmetry.stateAggregate_count_aboveSwapWithGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:14:51.696327+00:00
-- url     : https://prove2.me/submissions/8ecf0ce9-5a3f-4ea8-8d20-f72a6af8072a

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_38.hex_88.Thm_FD1D_TreeSymmetry_stateAggregate_count_aboveSwap

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m)
    {k : ℕ} (hkd : k ≤ d) (w : DyadicNode k) :
    (stateAggregate (inventorySwapWithGap v r hlevel x)).count k w =
      (stateAggregate x).count k w := by
  subst L
  exact stateAggregate_count_aboveSwap v x hkd w
end FD1D.TreeSymmetry
