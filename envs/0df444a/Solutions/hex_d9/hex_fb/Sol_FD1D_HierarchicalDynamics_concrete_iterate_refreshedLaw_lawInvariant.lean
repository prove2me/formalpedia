-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.concrete_iterate_refreshedLaw_lawInvariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:18:59.424065+00:00
-- url     : https://prove2.me/submissions/3c3a2a8e-b04a-45e6-9a58-aca8ebbda523

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Theorems.hex_66.hex_29.Thm_FD1D_TreeSymmetry_inventoryPerm_eq_inventoryStatePerm
import Theorems.hex_26.hex_77.Thm_FD1D_TreeSymmetry_concrete_kernel_equivariant
import Theorems.hex_32.hex_40.Thm_FD1D_assignmentState_perm
import Theorems.hex_e5.hex_0e.Thm_FD1D_iterate_refreshedLaw_lawInvariant_of_compatible


set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    {L m : ℕ} (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (n : ℕ) (d : Fin L) (v : DyadicNode d.val) :
    FiniteKernel.LawInvariant
      ((kernel (L := L) (m := m) a ha hm).iterate n
        (refreshedLaw L m))
      (TreeSymmetry.inventorySwap d.isLt v) := by
  apply iterate_refreshedLaw_lawInvariant_of_compatible
    (kernel (L := L) (m := m) a ha hm)
    (TreeSymmetry.leafSwap d.isLt v)
    (TreeSymmetry.inventorySwap d.isLt v)
  · intro ω
    calc
      assignmentState
          (assignmentPerm (TreeSymmetry.leafSwap d.isLt v) ω) =
          inventoryStatePerm (TreeSymmetry.leafSwap d.isLt v)
            (assignmentState ω) :=
        assignmentState_perm (TreeSymmetry.leafSwap d.isLt v) ω
      _ = TreeSymmetry.inventorySwap d.isLt v
          (assignmentState ω) := by
        rw [TreeSymmetry.inventorySwap,
          TreeSymmetry.inventoryPerm_eq_inventoryStatePerm]
  · exact TreeSymmetry.concrete_kernel_equivariant
      d.isLt v a ha hm
end FD1D.HierarchicalDynamics
