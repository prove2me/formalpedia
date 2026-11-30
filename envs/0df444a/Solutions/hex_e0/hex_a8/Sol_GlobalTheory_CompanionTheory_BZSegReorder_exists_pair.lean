-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSegReorder.exists_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:41.838434+00:00
-- url     : https://prove2.me/submissions/4e6c36d2-0a28-4c5d-80da-29a27a034d3c

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_84.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReorderOfUnlinkedCommuteSwap
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_CompanionTheory_BZSegReorder_exists_minimal_pair
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_SmGL_Segment_linked_iff_precedes
import Theorems.hex_90.hex_9b.Thm_GlobalTheory_SmGL_Segment_not_linked_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegReorder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZSegReorder
theorem _root_.solution {h : ℕ} (Δ : Fin h → Segment k) (hord : ∀ i j, i < j → ¬ (Δ i).Precedes (Δ j))
    (hlk : ∃ i j, (Δ i).Linked (Δ j)) :
    ∃ a b : Fin h, a < b ∧ (Δ b).Precedes (Δ a) ∧ ∀ c, a < c → c < b → ¬ (Δ c).Linked (Δ b) := by
  obtain ⟨i, j, hij⟩ := hlk
  have hne : i ≠ j := fun e => Segment.not_linked_self (Δ j) (e ▸ hij)
  have ex : ∃ a b : Fin h, a < b ∧ (Δ a).Linked (Δ b) := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, j, hlt, hij⟩
    · exact ⟨j, i, hlt, hij.symm⟩
  obtain ⟨a, b, hab, hlink, hmin⟩ := exists_minimal_pair (fun a b => (Δ a).Linked (Δ b)) ex
  exact ⟨a, b, hab, (Segment.linked_iff_precedes.1 hlink).resolve_left (hord a b hab), hmin⟩
end GlobalTheory.CompanionTheory.BZSegReorder
