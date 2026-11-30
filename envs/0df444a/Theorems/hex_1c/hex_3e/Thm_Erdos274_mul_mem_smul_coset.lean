-- Prove2me | Theorems.hex_1c.hex_3e.Thm_Erdos274_mul_mem_smul_coset
-- name    : Erdos274.mul_mem_smul_coset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:23:09.263293+00:00
-- url     : https://prove2.me/theorems/1c3e0722-1711-5d59-aa53-794aa83731e3
-- title:
--   Erdos274: mul mem smul coset
-- statement:
--   Cosets absorb right multiplication by subgroup elements.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L72-L75
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L72-L75

module
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ed.hex_c8.Def_Erdos274_Counting_FiniteFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.BourbakiWitt
public import Definitions.hex_05.hex_33.Def_Erdos274_FiniteGroup_PrimaryPart
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]
omit [Finite G]

theorem Erdos274.mul_mem_smul_coset {g y h : G} {H : Subgroup G}
    (hy : y ∈ g • (H : Set G)) (hh : h ∈ H) : y * h ∈ g • (H : Set G) := by sorry
