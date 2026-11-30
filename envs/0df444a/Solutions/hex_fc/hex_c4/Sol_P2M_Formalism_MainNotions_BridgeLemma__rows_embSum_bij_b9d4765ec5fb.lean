-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_embSum_bij_b9d4765ec5fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:13:02.770164+00:00
-- url     : https://prove2.me/submissions/0b7d94cf-508c-4f71-8a71-5bb030adb9b8

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_bf.hex_ce.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_card_emb_887bc1f5aa9a
import Theorems.hex_12.hex_94.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cc_notMem
import Theorems.hex_4a.hex_a5.Thm_Formalism_MainNotions_LocalModelPeriodLattices_conj_emb
import Theorems.hex_9c.hex_54.Thm_Formalism_MainNotions_LocalModelPeriodLattices_emb_injective
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open NumberField
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) : Function.Bijective (rows_embSum D) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · have key : ∀ τ τ' : D.what₂.Tau, embS D τ ≠ ComplexEmbedding.conjugate (embS D τ') := by
      intro τ τ' h
      unfold embS at h
      rw [LocalModelPeriodLattices.conj_emb] at h
      have h1 := LocalModelPeriodLattices.emb_injective D h
      apply LocalModelPeriodLattices.cc_notMem D.R.toFrame
      have h2 : D.R.cc =
          ((D.eTau τ : D.R.Psi) : D.R.GG) *
            ((D.eTau τ' : D.R.Psi) : D.R.GG)⁻¹ := by
        rw [h1]; group
      rw [h2]
      exact (D.R.Psi).mul_mem (D.eTau τ).2 ((D.R.Psi).inv_mem (D.eTau τ').2)
    have inj : ∀ τ τ' : D.what₂.Tau, embS D τ = embS D τ' → τ = τ' := fun τ τ' h =>
      D.eTau.injective (Subtype.ext (LocalModelPeriodLattices.emb_injective D h))
    rintro (τ | τ) (τ' | τ') h
    · exact congrArg Sum.inl (inj τ τ' h)
    · exact absurd h (key τ τ')
    · exact absurd h.symm (key τ' τ)
    · exact congrArg Sum.inr (inj τ τ' (star_injective h))
  · rw [Fintype.card_sum, D.what₂.card_Tau, rows_card_emb]; ring
end Formalism.MainNotions.BridgeLemma₂
