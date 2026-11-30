-- Prove2me | solution 1 for GlobalTheory.SeqCx.bd_mem_supported_of_eraseIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:48:29.379+00:00
-- url     : https://prove2.me/submissions/7917cc0f-954a-44f4-8938-908e78b3d4d2

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_f4.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryPrefixChain
import Definitions.hex_2a.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainCycleRetractionOfLinkExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open Classical
noncomputable section
open GlobalTheory GlobalTheory.SeqCx
namespace GlobalTheory.SeqCx
theorem _root_.solution {V : Type} {A B : Set (List V)}
    (h : ∀ l ∈ A, ∀ i < l.length, l.eraseIdx i ∈ B) {x : List V →₀ ℤ}
    (hx : x ∈ Finsupp.supported ℤ ℤ A) : bd V x ∈ Finsupp.supported ℤ ℤ B := by
  rw [Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl, rfl⟩ := hz
    simp only [bd, Finsupp.linearCombination_single, one_smul]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    exact Finsupp.single_mem_supported ℤ _ (h l hl i (Finset.mem_range.1 hi))
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [LinearMap.map_smul]
    exact Submodule.smul_mem _ r ha
end GlobalTheory.SeqCx
