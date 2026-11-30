-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.schur_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:14:51.002897+00:00
-- url     : https://prove2.me/submissions/efa61f02-2889-437d-84da-514c9adc2643

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Theorems.hex_e1.hex_e9.Thm_Formalism_MainNotions_BridgeCSchur_schur_selfAdjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Formalism.MainNotions.BridgeCSchur
theorem _root_.solution (𝒰 : Set (H →L[ℂ] H)) (hstar : ∀ U ∈ 𝒰, star U ∈ 𝒰)
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ U ∈ 𝒰, ∀ v ∈ S, U v ∈ S) → S = ⊥ ∨ S = ⊤)
    (A : H →L[ℂ] H) (hcomm : ∀ U ∈ 𝒰, Commute A U) : ∃ c : ℂ, A = c • (1 : H →L[ℂ] H) := by
  have hst : ∀ U ∈ 𝒰, Commute (star A) U := fun U hU => by
    have := (hcomm _ (hstar U hU)).star_star
    rwa [star_star] at this
  obtain ⟨c₁, h₁⟩ := schur_selfAdjoint 𝒰 hirr (realPart A : H →L[ℂ] H) (realPart A).2 (fun U hU => by
    rw [realPart_apply_coe]
    exact ((hcomm U hU).add_left (hst U hU)).smul_left _)
  obtain ⟨c₂, h₂⟩ := schur_selfAdjoint 𝒰 hirr (imaginaryPart A : H →L[ℂ] H) (imaginaryPart A).2
    (fun U hU => by
      rw [imaginaryPart_apply_coe]
      exact (((hcomm U hU).sub_left (hst U hU)).smul_left _).smul_left _)
  refine ⟨(c₁ : ℂ) + Complex.I * c₂, ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart A]
  rw [h₁, h₂, smul_smul, ← add_smul]
end Formalism.MainNotions.BridgeCSchur
