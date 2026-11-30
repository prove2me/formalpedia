-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.kernel_equivariant_subtreeSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:47:42.339055+00:00
-- url     : https://prove2.me/submissions/28264e83-daa8-46c7-980d-cb13a5ed9746

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_cf.hex_a1.Thm_FD1D_V5_TreeSymmetry_deletionRule_prob_subtreeSwap
import Theorems.hex_e7.hex_a8.Thm_FD1D_TreeSymmetry_deletionKernel_equivariant


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreeSymmetry
theorem _root_.solution
    {d n m : ℕ} (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (Dynamics.kernel
        (L := (d + 1) + n) (m := m) a ha hm).Equivariant
      (inventoryPerm (subtreeSwap v n)) := by
  exact FD1D.TreeSymmetry.deletionKernel_equivariant
    (Dynamics.deletionRule a ha hm)
    (subtreeSwap v n)
    (deletionRule_prob_subtreeSwap v a ha hm)
end FD1D.V5.TreeSymmetry
