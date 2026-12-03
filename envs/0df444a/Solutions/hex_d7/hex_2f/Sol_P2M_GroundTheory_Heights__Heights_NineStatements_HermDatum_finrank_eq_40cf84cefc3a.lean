-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_finrank_eq_40cf84cefc3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T21:32:52.422153+00:00
-- url     : https://prove2.me/submissions/92a09020-e495-4c69-887b-7dd412c2a205

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_85.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_LinearIndependentReal
import Theorems.hex_66.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_emb_or_conj_294b76059b1d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace HermDatum
theorem _root_.solution (A : HermDatum Em Ψ N j) : Module.finrank ℚ Em = 2 * Fintype.card Ψ := by
  classical
  let g : Ψ ⊕ Ψ → (Em →+* ℂ) := Sum.elim A.emb fun τ => (starRingEnd ℂ).comp (A.emb τ)
  have hconj : ∀ τ τ', A.emb τ ≠ (starRingEnd ℂ).comp (A.emb τ') := by
    intro τ τ' h
    have h1 := (A.cmType (A.emb τ')).1 ⟨τ', rfl⟩
    refine h1 ⟨τ, ?_⟩
    rw [h]
  have hg : Function.Bijective g := by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (A.emb_inj h)
      · exact absurd h (hconj a b)
      · exact absurd h.symm (hconj b a)
      · refine congrArg Sum.inr (A.emb_inj (RingHom.ext fun x => ?_))
        have := congrArg (fun φ : Em →+* ℂ => starRingEnd ℂ (φ x)) h
        simpa [g] using this
    · intro σ
      obtain ⟨τ, h | h⟩ := A.exists_emb_or_conj σ
      exacts [⟨Sum.inl τ, h⟩, ⟨Sum.inr τ, h⟩]
  rw [← NumberField.Embeddings.card Em ℂ, ← Fintype.card_of_bijective hg, Fintype.card_sum]
  ring
end HermDatum
end GroundTheory.Heights₂.Heights.NineStatements
