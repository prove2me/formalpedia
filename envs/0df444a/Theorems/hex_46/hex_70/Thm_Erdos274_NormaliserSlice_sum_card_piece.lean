-- Prove2me | Theorems.hex_46.hex_70.Thm_Erdos274_NormaliserSlice_sum_card_piece
-- name    : Erdos274.NormaliserSlice.sum_card_piece
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:38.831927+00:00
-- url     : https://prove2.me/theorems/46702b08-e715-4fd6-b05b-dd03e33b28ae
-- title:
--   Normaliser Slice: sum card piece
-- statement:
--   The pieces of a part, over all slices, have total size `|Hᵢ|`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L90-L102
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L90-L102

module
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
open scoped Pointwise
universe u v
open Erdos274.NormaliserSlice
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι) (N : Subgroup G)

theorem Erdos274.NormaliserSlice.sum_card_piece [Fintype (G ⧸ N)] (i : ι) :
    ∑ δ : G ⧸ N, (piece C N i δ).card = Nat.card (C.parts i) := by sorry
