-- Prove2me | Theorems.hex_32.hex_4d.Thm_Erdos274_subgroup_enatCard_eq_iff_index_eq
-- name    : Erdos274.subgroup_enatCard_eq_iff_index_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:28.175633+00:00
-- url     : https://prove2.me/theorems/324d0680-ce19-47d7-bf7e-299e95c2c844
-- title:
--   Erdos274: subgroup enat Card eq iff index eq
-- statement:
--   The Erdos274 construction uses the subgroup enat Card eq iff index eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L77-L80
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L77-L80

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]

theorem Erdos274.subgroup_enatCard_eq_iff_index_eq (H K : Subgroup G) :
    ENat.card H = ENat.card K ↔ H.index = K.index := by sorry
