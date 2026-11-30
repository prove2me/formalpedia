-- Prove2me | Theorems.hex_01.hex_cc.Thm_Erdos274_smul_set_eq_of_mem
-- name    : Erdos274.smul_set_eq_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:01.954807+00:00
-- url     : https://prove2.me/theorems/01ccc383-d162-4253-99c8-1b8551a8af5c
-- title:
--   Erdos274: smul set eq of mem
-- statement:
--   A coset containing `y` equals the `y`-translate of the subgroup.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L66-L68
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L66-L68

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

theorem Erdos274.smul_set_eq_of_mem {a y : G} {L : Subgroup G}
    (hy : y ∈ a • (L : Set G)) : a • (L : Set G) = y • (L : Set G) := by sorry
