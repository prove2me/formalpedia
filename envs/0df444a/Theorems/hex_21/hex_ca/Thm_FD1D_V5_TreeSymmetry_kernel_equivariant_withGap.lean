-- Prove2me | Theorems.hex_21.hex_ca.Thm_FD1D_V5_TreeSymmetry_kernel_equivariant_withGap
-- name    : FD1D.V5.TreeSymmetry.kernel_equivariant_withGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:44.810492+00:00
-- url     : https://prove2.me/theorems/21ca1276-2c27-56ab-8703-a7403d0e57f1
-- title:
--   Tree Symmetry: kernel equivariant with Gap
-- statement:
--   The Tree Symmetry construction uses the kernel equivariant with Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L433-L440
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Symmetry.lean#L433-L440

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}

theorem FD1D.V5.TreeSymmetry.kernel_equivariant_withGap
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (Dynamics.kernel (L := L) (m := m) a ha hm).Equivariant
      (inventorySwapWithGap v r hlevel) := by sorry
