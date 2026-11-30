-- Prove2me | Theorems.hex_2f.hex_8d.Thm_FD1D_V5_TreeSymmetry_kernel_equivariant
-- name    : FD1D.V5.TreeSymmetry.kernel_equivariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:45:54.791517+00:00
-- url     : https://prove2.me/theorems/2f8d7be1-4c30-4bc1-b619-76d2dc053a82
-- title:
--   Tree Symmetry: kernel equivariant
-- statement:
--   The Tree Symmetry construction uses the kernel equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L442-L448
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L442-L448

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.kernel_equivariant
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (Dynamics.kernel (L := L) (m := m) a ha hm).Equivariant
      (inventorySwap hdL v) := by sorry
