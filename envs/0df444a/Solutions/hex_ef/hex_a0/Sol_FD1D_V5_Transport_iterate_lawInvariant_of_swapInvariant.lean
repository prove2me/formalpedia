-- Prove2me | solution 1 for FD1D.V5.Transport.iterate_lawInvariant_of_swapInvariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:10:46.713051+00:00
-- url     : https://prove2.me/submissions/db51c0d3-586d-4fb3-9149-27ec69550145

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_19.hex_2a.Thm_FD1D_FiniteKernel_iterate_lawInvariant
import Theorems.hex_2f.hex_8d.Thm_FD1D_V5_TreeSymmetry_kernel_equivariant


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hinv : ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant μ
        (FD1D.TreeSymmetry.inventorySwap d.isLt v))
    (n : ℕ) :
    ∀ (d : Fin L) (v : DyadicNode d.val),
      FiniteKernel.LawInvariant
        ((Dynamics.kernel a ha hm).iterate n μ)
        (FD1D.TreeSymmetry.inventorySwap d.isLt v) := by
  intro d v
  exact FiniteKernel.iterate_lawInvariant
    (V5.TreeSymmetry.kernel_equivariant d.isLt v a ha hm)
    (hinv d v) n
end FD1D.V5.Transport
