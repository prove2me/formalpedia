-- Prove2me | Theorems.hex_42.hex_08.Thm_Erdos274_commutator_self_eq_bot_of_minimal_normal
-- name    : Erdos274.commutator_self_eq_bot_of_minimal_normal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:50.027945+00:00
-- url     : https://prove2.me/theorems/4208344b-4e84-4df6-869e-5240036c54aa
-- title:
--   Erdos274: commutator self eq bot of minimal normal
-- statement:
--   A minimal nontrivial normal subgroup `M` of a solvable group is **commutative**: the
--   commutator subgroup `⁅M, M⁆` is normal in the ambient group and, by solvability, strictly
--   below `M`, so minimality forces `⁅M, M⁆ = ⊥`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/MinimalNormal.lean#L54-L61
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/MinimalNormal.lean#L54-L61

module
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
set_option autoImplicit true
@[expose] public section
public section
open scoped IsMulCommutative
open Erdos274

theorem Erdos274.commutator_self_eq_bot_of_minimal_normal {L : Type*} [Group L] [Group.IsSolvable L]
    {M : Subgroup L} (hMn : M.Normal) (hMne : M ≠ ⊥)
    (hmin : ∀ N : Subgroup L, N.Normal → N ≠ ⊥ → N ≤ M → N = M) :
    ⁅M, M⁆ = ⊥ := by sorry
