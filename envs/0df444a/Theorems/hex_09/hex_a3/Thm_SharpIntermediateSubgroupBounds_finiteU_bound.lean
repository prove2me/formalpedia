-- Prove2me | Theorems.hex_09.hex_a3.Thm_SharpIntermediateSubgroupBounds_finiteU_bound
-- name    : SharpIntermediateSubgroupBounds.finiteU_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T05:44:07.230056+00:00
-- url     : https://prove2.me/theorems/09a32851-ac77-457d-8430-4c9a4c186165
-- title:
--   Sharp Intermediate Subgroup Bounds: finite U bound
-- statement:
--   Finite `U` bound for the whole interval.
--
--   Source: https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/blob/522d6dfcb5d25d47455375e3df0f8a561b7b780b/SharpIntermediateSubgroupBounds/Packing.lean#L331-L354
-- source:
--   https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/blob/522d6dfcb5d25d47455375e3df0f8a561b7b780b/SharpIntermediateSubgroupBounds/Packing.lean#L331-L354

import Definitions.hex_1c.hex_38.Def_SharpIntermediateSubgroupBounds_Escape
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring
import Definitions.hex_f0.hex_c3.Def_SharpIntermediateSubgroupBounds_Packing
set_option autoImplicit true
open SharpIntermediateSubgroupBounds
open scoped BigOperators
noncomputable section
universe u
variable {G : Type u} [Group G] [Fintype G]
attribute [local instance] SharpIntermediateSubgroupBounds.packingSubgroupDecidableEq
attribute [local instance] SharpIntermediateSubgroupBounds.subgroupFinite

theorem SharpIntermediateSubgroupBounds.finiteU_bound {H : Subgroup G} (hn : 1 < H.index)
    {q : ℕ} (hq : 1 < q) (hqp : q ≤ H.index.minFac) :
    (Nat.card (interval H) : ℚ) ≤ finiteUQ H.index q := by sorry
