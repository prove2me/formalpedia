-- Prove2me | Theorems.hex_41.hex_52.Thm_Furedi_card_edgeSet_add_le
-- name    : Furedi.card_edgeSet_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:23:10.293837+00:00
-- url     : https://prove2.me/theorems/4152b58a-dc18-5445-84d9-7091f39f0522
-- title:
--   Furedi: card edge Set add le
-- statement:
--   **Füredi's partition inequality.** Every `K_{p+1}`-free finite graph has a partition into
--   `p` parts (the fibres of `f`) such that the number of edges of `G` plus the number of edges of
--   `G` inside the parts is at most the number of edges of the complete `p`-partite graph on these
--   parts.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L173-L199
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L173-L199

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]

theorem Furedi.card_edgeSet_add_le {W : Type*} [Finite W] (G : SimpleGraph W) {p : ℕ} (hp : 0 < p)
    (hG : G.CliqueFree (p + 1)) :
    ∃ f : W → Fin p, G.edgeSet.ncard + (G \ (⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤
      ((⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard := by sorry
