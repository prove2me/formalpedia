-- Prove2me | Theorems.hex_0a.hex_db.Thm_Erdos274_ncard_image_mk_smul_coset
-- name    : Erdos274.ncard_image_mk_smul_coset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:33.020981+00:00
-- url     : https://prove2.me/theorems/0adb4f12-2cbb-5fd0-baa1-a180aab4f7d6
-- title:
--   Erdos274: ncard image mk smul coset
-- statement:
--   The image in `G ⧸ K` of a coset of `L` has `|L.map (mk' K)|` elements.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L161-L167
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimaryPart.lean#L161-L167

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

theorem Erdos274.ncard_image_mk_smul_coset (K : Subgroup G) [K.Normal] (x : G)
    (L : Subgroup G) :
    ((QuotientGroup.mk '' (x • (L : Set G))) : Set (G ⧸ K)).ncard =
      Nat.card (L.map (QuotientGroup.mk' K)) := by sorry
