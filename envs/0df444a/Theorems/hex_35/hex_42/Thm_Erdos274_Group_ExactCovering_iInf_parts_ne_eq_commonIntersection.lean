-- Prove2me | Theorems.hex_35.hex_42.Thm_Erdos274_Group_ExactCovering_iInf_parts_ne_eq_commonIntersection
-- name    : Erdos274.Group.ExactCovering.iInf_parts_ne_eq_commonIntersection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:07.501828+00:00
-- url     : https://prove2.me/theorems/354217d2-8bf0-5e95-8406-40f9ab9a1a32
-- title:
--   Exact Covering: i Inf parts ne eq common Intersection
-- statement:
--   Deletng any one part does not enlarge the common intersection of an exact coset cover.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/FiniteIndex.lean#L170-L184
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/FiniteIndex.lean#L170-L184

module
public import Definitions.hex_fe.hex_c3.Def_Erdos274_Defs
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Tactic.Linarith
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open Erdos274.Group Erdos274.Group.ExactCovering
variable (P : Group.ExactCovering G ι)

theorem Erdos274.Group.ExactCovering.iInf_parts_ne_eq_commonIntersection (k : ι) :
    (⨅ i : {i // i ≠ k}, P.parts i.1) = P.commonIntersection := by sorry
