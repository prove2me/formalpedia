-- Prove2me | Theorems.hex_26.hex_77.Thm_FD1D_TreeSymmetry_concrete_kernel_equivariant
-- name    : FD1D.TreeSymmetry.concrete_kernel_equivariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:11.349047+00:00
-- url     : https://prove2.me/theorems/2677bf30-6868-4ecc-86f7-8b68556359b8
-- title:
--   Tree Symmetry: concrete kernel equivariant
-- statement:
--   The Tree Symmetry construction uses the concrete kernel equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1087-L1093
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L1087-L1093

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.concrete_kernel_equivariant
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (HierarchicalDynamics.kernel (L := L) (m := m) a ha hm).Equivariant
      (inventorySwap hdL v) := by sorry
