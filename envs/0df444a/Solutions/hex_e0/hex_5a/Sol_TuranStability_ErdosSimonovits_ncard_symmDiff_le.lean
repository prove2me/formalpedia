-- Prove2me | solution 1 for TuranStability.ErdosSimonovits.ncard_symmDiff_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:06:04.142384+00:00
-- url     : https://prove2.me/submissions/54e13f96-2ecf-475e-9a0c-7d9952b91e2e

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
public import Definitions.hex_bc.hex_ba.Def_TuranStability_Embedding
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open ErdosSimonovits
namespace ErdosSimonovits
theorem _root_.solution {W : Type*} [Finite W] {G G' : SimpleGraph W} (h : G' ≤ G)
    (K : SimpleGraph W) :
    (symmDiff G K).edgeSet.ncard ≤
      (symmDiff G' K).edgeSet.ncard + (G.edgeSet.ncard - G'.edgeSet.ncard) := by
  have hle : symmDiff G K ≤ symmDiff G' K ⊔ (G \ G') := by
    intro x y hxy
    simp only [symmDiff_def, sup_adj, sdiff_adj] at hxy ⊢
    by_cases h1 : G'.Adj x y
    · have := h h1
      tauto
    · rcases hxy with hxy | hxy
      · tauto
      · exact Or.inl (Or.inr ⟨hxy.1, fun h2 ↦ hxy.2 (h h2)⟩)
  calc (symmDiff G K).edgeSet.ncard ≤ (symmDiff G' K ⊔ (G \ G')).edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono hle) (Set.toFinite _)
    _ ≤ (symmDiff G' K).edgeSet.ncard + (G \ G').edgeSet.ncard := by
        rw [edgeSet_sup]; exact Set.ncard_union_le _ _
    _ = _ := by
        rw [edgeSet_sdiff, Set.ncard_sdiff (edgeSet_mono h) (Set.toFinite _)]
end ErdosSimonovits
