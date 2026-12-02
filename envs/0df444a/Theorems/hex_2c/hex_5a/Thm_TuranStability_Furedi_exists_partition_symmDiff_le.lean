-- Prove2me | Theorems.hex_2c.hex_5a.Thm_TuranStability_Furedi_exists_partition_symmDiff_le
-- name    : TuranStability.Furedi.exists_partition_symmDiff_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:46:40.252917+00:00
-- url     : https://prove2.me/theorems/2c5a263d-7be4-5c6e-86e4-1a718488923b
-- title:
--   Furedi: exists partition symm Diff le
-- statement:
--   **Füredi's theorem, edit-distance form.** Under the hypotheses of `furedi`, there is a
--   partition into `p` parts with at most `t` edges of `G` inside the parts, and `G` differs from the
--   complete `p`-partite graph on these parts in at most `3 t` edges.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L233-L249
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L233-L249

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]

theorem TuranStability.Furedi.exists_partition_symmDiff_le (G : SimpleGraph V) {p t : ℕ} (hp : 0 < p)
    (hG : G.CliqueFree (p + 1)) (ht : (SimpleGraph.turanGraph (card V) p).edgeFinset.card ≤ G.edgeSet.ncard + t) :
    ∃ f : V → Fin p, (G \ (⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤ t ∧
      (symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard ≤ 3 * t := by sorry

alias «Furedi».«exists_partition_symmDiff_le» := TuranStability.Furedi.exists_partition_symmDiff_le
