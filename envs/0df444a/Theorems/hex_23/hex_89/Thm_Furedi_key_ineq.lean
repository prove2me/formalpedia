-- Prove2me | Theorems.hex_23.hex_89.Thm_Furedi_key_ineq
-- name    : Furedi.key_ineq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:23:10.351823+00:00
-- url     : https://prove2.me/theorems/238959a3-2bea-59ad-b96c-be529d142c6c
-- title:
--   Furedi: key ineq
-- statement:
--   The Furedi construction uses the key ineq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L49-L158
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L49-L158

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]
variable {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]

theorem Furedi.key_ineq (p : ℕ) : ∀ S : Finset W, (∀ t ⊆ S, ¬ G.IsNClique (p + 1) t) →
    ∃ f : W → ℕ, (∀ w ∈ S, f w < p) ∧ lhsCount G S f ≤ rhsCount S f := by sorry
