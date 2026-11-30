-- Prove2me | Theorems.hex_35.hex_44.Thm_Erdos274_injOn_mk_smul_coset_of_inf_eq_bot
-- name    : Erdos274.injOn_mk_smul_coset_of_inf_eq_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:17.857062+00:00
-- url     : https://prove2.me/theorems/354473e9-0765-43ec-a731-af8c233b78e1
-- title:
--   Erdos274: inj On mk smul coset of inf eq bot
-- statement:
--   If `P ⊓ Q = ⊥`, the quotient map `G → G ⧸ P` is injective on any coset
--   of `Q`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L111-L129
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L111-L129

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

theorem Erdos274.injOn_mk_smul_coset_of_inf_eq_bot {P Q : Subgroup G} (hPQ : P ⊓ Q = ⊥)
    (z : G) :
    Set.InjOn (QuotientGroup.mk : G → G ⧸ P) (z • (Q : Set G)) := by sorry
