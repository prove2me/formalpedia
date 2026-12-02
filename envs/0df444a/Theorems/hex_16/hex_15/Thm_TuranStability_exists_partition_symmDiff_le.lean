-- Prove2me | Theorems.hex_16.hex_15.Thm_TuranStability_exists_partition_symmDiff_le
-- name    : TuranStability.exists_partition_symmDiff_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:08:22.146589+00:00
-- url     : https://prove2.me/theorems/1615ee22-8eae-55b8-b889-af3a3d2e63d9
-- title:
--   Turan Stability: exists partition symm Diff le
-- statement:
--   **Füredi's theorem, edit-distance form.** Under the hypotheses of `furedi`, there is a
--   partition into `p` parts with at most `t` edges of `G` inside the parts, and `G` differs from the
--   complete `p`-partite graph on these parts in at most `3 t` edges.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L53-L57
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L53-L57

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_2c.hex_5a.Thm_TuranStability_Furedi_exists_partition_symmDiff_le

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {V : Type*} [Fintype V]

theorem TuranStability.exists_partition_symmDiff_le (G : SimpleGraph V) {p t : ℕ} (hp : 0 < p)
    (hG : G.CliqueFree (p + 1)) (ht : (SimpleGraph.turanGraph (card V) p).edgeFinset.card ≤ G.edgeSet.ncard + t) :
    ∃ f : V → Fin p, (G \ (⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤ t ∧
      (symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard ≤ 3 * t := by sorry
