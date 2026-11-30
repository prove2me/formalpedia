-- Prove2me | solution 1 for GlobalTheory.UniSeqBasic.mem_uniM_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:41:19.25501+00:00
-- url     : https://prove2.me/submissions/8cebefdf-236d-4dee-a053-72e90a886b4b

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_76.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedAndPermAndLinearEquivInvariantUniM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.UniSeqBasic
namespace GlobalTheory.UniSeqBasic
theorem _root_.solution (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (l : List M) :
    l ∈ uniM R M ↔ ∃ γ : List (M × (M →ₗ[R] R)), γ.map Prod.fst = l ∧
      (∀ p ∈ γ, p.2 p.1 = 1) ∧ γ.Pairwise (Orth R M) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(List.finRange l.length).map (fun i => (l.get i, f i)), ?_, ?_, ?_⟩
    · apply List.ext_getElem <;> simp
    · intro p hp
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      simpa using hf i i
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange l.length).imp fun {i j} hij => ?_
      have hne : i ≠ j := ne_of_lt hij
      exact ⟨by simpa [hne] using hf i j, by simpa [hne.symm] using hf j i⟩
  · rintro ⟨γ, rfl, hone, hpw⟩
    refine ⟨fun i => (γ[i.1]'(by simpa using i.2)).2, fun i j => ?_⟩
    have hi : i.1 < γ.length := by simpa using i.2
    have hj : j.1 < γ.length := by simpa using j.2
    rw [List.pairwise_iff_getElem] at hpw
    simp only [List.get_eq_getElem, List.getElem_map]
    split_ifs with hij
    · subst hij
      exact hone _ (List.getElem_mem _)
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact (hpw _ _ hi hj h).1
      · exact (hpw _ _ hj hi h).2
end GlobalTheory.UniSeqBasic
