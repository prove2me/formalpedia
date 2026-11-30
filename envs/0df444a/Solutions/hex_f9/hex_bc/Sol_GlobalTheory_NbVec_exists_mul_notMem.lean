-- Prove2me | solution 1 for GlobalTheory.NbVec.exists_mul_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:12:03.304263+00:00
-- url     : https://prove2.me/submissions/3a569c4f-bb2f-476c-843d-df977334573d

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_1e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbour
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.NbVec
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.NbVec
theorem _root_.solution {P : Ideal (𝓞 K)} (hP0 : P ≠ ⊥) {θ : K}
    (h : ∀ p ∈ P, (p : K) * θ ∈ (algebraMap (𝓞 K) K).range) (hθ : θ ∉ (algebraMap (𝓞 K) K).range) :
    ∃ p ∈ P, ∃ a : 𝓞 K, a ∉ P ∧ (a : K) = (p : K) * θ := by
  by_contra hcon
  push_neg at hcon
  apply hθ
  have hint : IsIntegral (𝓞 K) θ := by
    refine isIntegral_of_smul_mem_submodule (Submodule.map (Algebra.linearMap (𝓞 K) K) P) ?_
      ((IsNoetherian.noetherian P).map _) θ ?_
    · intro hb
      apply hP0
      rw [eq_bot_iff]
      intro p hp
      have : algebraMap (𝓞 K) K p ∈ Submodule.map (Algebra.linearMap (𝓞 K) K) P := ⟨p, hp, rfl⟩
      rw [hb, Submodule.mem_bot] at this
      exact (FaithfulSMul.algebraMap_injective (𝓞 K) K) (this.trans (map_zero _).symm)
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨a, ha⟩ := h p hp
      have haP : a ∈ P := by
        by_contra hn
        exact hcon p hp a hn ha
      exact ⟨a, haP, by rw [smul_eq_mul, mul_comm]; exact ha⟩
  exact IsIntegrallyClosed.algebraMap_eq_of_integral hint
end GlobalTheory.NbVec
