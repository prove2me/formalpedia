-- Prove2me | solution 1 for FD1D.TreeSymmetry.subtreeSwap_zero_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:03:09.249132+00:00
-- url     : https://prove2.me/submissions/ba83e611-b43f-4c38-9f5c-d18702b0510c

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
namespace FD1D.TreeSymmetry
theorem _root_.solution {d : ℕ} (v : DyadicNode d)
    {w : DyadicNode (d + 1)}
    (hleft : w ≠ leftChild v) (hright : w ≠ rightChild v) :
    subtreeSwap v 0 w = w :=
  Equiv.swap_apply_of_ne_of_ne hleft hright
end FD1D.TreeSymmetry
