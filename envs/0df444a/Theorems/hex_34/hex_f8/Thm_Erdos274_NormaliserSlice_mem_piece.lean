-- Prove2me | Theorems.hex_34.hex_f8.Thm_Erdos274_NormaliserSlice_mem_piece
-- name    : Erdos274.NormaliserSlice.mem_piece
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:31:34.194808+00:00
-- url     : https://prove2.me/theorems/34f88dd0-0553-5ced-9356-3df34ef56bd5
-- title:
--   Normaliser Slice: mem piece
-- statement:
--   The Normaliser Slice construction uses the mem piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L38-L41
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Pieces.lean#L38-L41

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

theorem Erdos274.NormaliserSlice.mem_piece {i : ι} {δ : G ⧸ N} {x : G} :
    x ∈ piece C N i δ ↔ x ∈ C.reps i • (C.parts i : Set G) ∧ (x : G ⧸ N) = δ := by sorry
