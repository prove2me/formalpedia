-- Prove2me | Theorems.hex_3f.hex_bd.Thm_Erdos274_SevenJoin_index_div_head
-- name    : Erdos274.SevenJoin.index_div_head
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:07.164927+00:00
-- url     : https://prove2.me/theorems/3fbdb3d8-3882-5555-9ff7-56fe7e547352
-- title:
--   Seven Join: index div head
-- statement:
--   The Seven Join construction uses the index div head property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L83-L84
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L83-L84

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
variable [F.Normal]

theorem Erdos274.SevenJoin.index_div_head (j : κ) : F.index / head C F j = sz C F j := by sorry
