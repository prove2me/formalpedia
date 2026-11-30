-- Prove2me | Theorems.hex_22.hex_7c.Thm_Erdos274_cardinalMk_subgroup_eq_of_finiteIndex
-- name    : Erdos274.cardinalMk_subgroup_eq_of_finiteIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:18.775329+00:00
-- url     : https://prove2.me/theorems/227ced97-7758-4813-948d-d735d5bc2f59
-- title:
--   Erdos274: cardinal Mk subgroup eq of finite Index
-- statement:
--   A finite-index subgroup of an infinite group has the same true cardinality as the group.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L144-L163
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cardinality.lean#L144-L163

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G]

theorem Erdos274.cardinalMk_subgroup_eq_of_finiteIndex [Infinite G] (H : Subgroup G)
    (hH : H.FiniteIndex) : #H = #G := by sorry
