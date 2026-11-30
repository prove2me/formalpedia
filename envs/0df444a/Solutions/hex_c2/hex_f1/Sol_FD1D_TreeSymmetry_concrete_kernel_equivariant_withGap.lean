-- Prove2me | solution 1 for FD1D.TreeSymmetry.concrete_kernel_equivariant_withGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:04:30.90745+00:00
-- url     : https://prove2.me/submissions/9de4bad5-e1a2-4a1b-8cf5-0e4cd6f48113

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_89.hex_5f.Thm_FD1D_TreeSymmetry_concrete_kernel_equivariant_subtreeSwap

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
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (HierarchicalDynamics.kernel (L := L) (m := m) a ha hm).Equivariant
      (inventorySwapWithGap v r hlevel) := by
  subst L
  exact concrete_kernel_equivariant_subtreeSwap v a ha hm
end FD1D.TreeSymmetry
