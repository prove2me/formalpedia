-- Prove2me | solution 1 for GlobalTheory.ConjugateType.isKTypeOf_conjRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:45:25.426232+00:00
-- url     : https://prove2.me/submissions/2c6177a4-ee99-4bb2-90e5-e95c5a1816f0

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_37.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeight
import Theorems.hex_e1.hex_a4.Thm_GlobalTheory_ConjugateType_map_star_star
import Theorems.hex_a3.hex_af.Thm_GlobalTheory_ConjugateType_map_star_mem_K
import Theorems.hex_d2.hex_d9.Thm_GlobalTheory_ConjugateType_isWtOn_conjRep_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjugateType
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.ConjugateType
theorem _root_.solution [FiniteDimensional ℂ H] {ε : Fin k → Bool} {σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H)}
    {Λ : Fin k → ℝ} (h : IsKTypeOf ε σ Λ ⊤) : IsKTypeOf ε (conjRep σ) Λ ⊤ := by
  obtain ⟨-, -, h3, ⟨v, -, hv0, hv⟩, h5⟩ := h
  refine ⟨inferInstance, fun _ _ _ _ => trivial, fun S _ hS => ?_,
    ⟨ConjSp.mk v, trivial, hv0, (isWtOn_conjRep_iff ε σ Λ _).2 hv⟩,
    fun μ w _ hw0 hw => h5 μ (ConjSp.out w) trivial hw0 ((isWtOn_conjRep_iff ε σ μ w).1 hw)⟩
  have hst : IsKStableOn ε σ (ConjSp.unsub S) := by
    intro g hg w hw
    have h1 : ConjSp.mk (σ ((g.map star).map star) w) ∈ S := hS _ (map_star_mem_K hg) (ConjSp.mk w) hw
    rw [map_star_star] at h1
    exact h1
  rcases h3 _ le_top hst with h0 | h0
  · left
    rw [eq_bot_iff]
    intro w hw
    have : ConjSp.out w ∈ ConjSp.unsub S := hw
    rw [h0] at this
    exact this
  · right
    rw [eq_top_iff]
    intro w _
    have : ConjSp.out w ∈ ConjSp.unsub S := by rw [h0]; trivial
    exact this
end GlobalTheory.ConjugateType
