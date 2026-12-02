-- Prove2me | Theorems.hex_3b.hex_6b.Thm_TuranStability_card_edgeSet_add_le
-- name    : TuranStability.card_edgeSet_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:08:12.806898+00:00
-- url     : https://prove2.me/theorems/3b6ba6ff-ac08-5466-8943-258182f41d22
-- title:
--   Turan Stability: card edge Set add le
-- statement:
--   **Füredi's partition inequality.** Every `K_{p+1}`-free finite graph has a partition into
--   `p` parts (the fibres of `f`) such that the number of edges of `G` plus the number of edges of
--   `G` inside the parts is at most the number of edges of the complete `p`-partite graph on these
--   parts.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L36-L40
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L36-L40

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_c8.hex_0b.Thm_TuranStability_Furedi_card_edgeSet_add_le

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {V : Type*} [Fintype V]

theorem TuranStability.card_edgeSet_add_le {W : Type*} [Finite W] (G : SimpleGraph W) {p : ℕ} (hp : 0 < p)
    (hG : G.CliqueFree (p + 1)) :
    ∃ f : W → Fin p, G.edgeSet.ncard + (G \ (⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤
      ((⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard := by sorry
