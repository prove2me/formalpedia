-- Prove2me | solution 1 for FD1D.TreeSymmetry.leafSwap_exchanges_leftBlock_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:08:40.55605+00:00
-- url     : https://prove2.me/submissions/9abdb311-da01-4fa4-9edf-4f2d40fd2de6

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_79.hex_56.Thm_FD1D_TreeSymmetry_leafSwapWithGap_exchanges_leftBlock

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L : ℕ} (hdL : d < L) (v : DyadicNode d) (w : DyadicNode L) :
    leafSwap hdL v w ∈
        leafBlock (show d + 1 ≤ L by omega) (rightChild v) ↔
      w ∈ leafBlock (show d + 1 ≤ L by omega) (leftChild v) :=
  leafSwapWithGap_exchanges_leftBlock
    v (L - (d + 1)) (by omega) w
end FD1D.TreeSymmetry
