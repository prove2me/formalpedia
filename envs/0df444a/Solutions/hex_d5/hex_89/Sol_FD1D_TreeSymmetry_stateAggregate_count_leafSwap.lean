-- Prove2me | solution 1 for FD1D.TreeSymmetry.stateAggregate_count_leafSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:20:14.354861+00:00
-- url     : https://prove2.me/submissions/278a37f2-7b21-453d-8979-441c7f7d2b2b

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_0b.hex_d3.Thm_FD1D_TreeSymmetry_stateAggregate_count_leafSwapWithGap

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (stateAggregate (inventorySwap hdL v x)).count L
        (leafSwap hdL v w) =
      (stateAggregate x).count L w :=
  stateAggregate_count_leafSwapWithGap v (L - (d + 1)) (by omega) x w
end FD1D.TreeSymmetry
