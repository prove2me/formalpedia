-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_of_blowUpLocRing_le_afb3c89a9398
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:20.798134+00:00
-- url     : https://prove2.me/submissions/18054e40-2a5f-483c-bf07-d0fe1850ea59

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj
import Theorems.hex_9c.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_blowUpOf_of_isMultiHomog_79e027f6334b
import Theorems.hex_5c.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_algebraMap_blowUpEval_ne_zero_15736cbe96b4
import Theorems.hex_0f.hex_60.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_eq_div_of_mem_blowUpLocRing_f74838c530c9
import Theorems.hex_c4.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_monomial_not_mem_of_isMultiHomog_fea45bbe08d2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
variable {R : Type*} [CommRing R] {K : Type} [DecidableEq K] {ι : K → Type} {J : Type}
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {P : Ideal (MRing ι R)} [P.IsPrime] {u : J → MRing ι R}
    {Q Q' : Ideal (MRing (extIdx ι J) R)} (hQ : Q.IsPrime) (hrel : IsRelevant Q)
    (hle : blowUpOf P u ≤ Q) (hle' : blowUpOf P u ≤ Q')
    (hsub : blowUpLocRing P u Q' ≤ blowUpLocRing P u Q) {F : MRing (extIdx ι J) R} {b : Option K → ℕ}
    (hF : IsMultiHomog F b) (hFQ : F ∈ Q) : F ∈ Q' := by
  by_contra hFQ'
  have hF0 : F ≠ 0 := fun h => hFQ' (h ▸ Q'.zero_mem)
  obtain ⟨M, hM, hMQ⟩ := exists_monomial_not_mem_of_isMultiHomog hQ hrel hF hF0
  have hz : algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (blowUpEval P u M) /
      algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (blowUpEval P u F) ∈
        blowUpLocRing P u Q :=
    hsub (Subring.subset_closure ⟨b, M, F, hM, hF, hFQ', rfl⟩)
  obtain ⟨b₁, F₁, G₁, hF₁, hG₁, hG₁Q, heq⟩ := exists_eq_div_of_mem_blowUpLocRing hQ hle hz
  rw [div_eq_div_iff (algebraMap_blowUpEval_ne_zero hle' hF hFQ')
    (algebraMap_blowUpEval_ne_zero hle hG₁ hG₁Q)] at heq
  have hinj : blowUpEval P u M * blowUpEval P u G₁ = blowUpEval P u F₁ * blowUpEval P u F :=
    IsFractionRing.injective (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (by
      rw [map_mul, map_mul]
      exact heq)
  have h0 : blowUpEval P u (M * G₁ - F * F₁) = 0 := by
    rw [map_sub, map_mul, map_mul, hinj]
    ring
  have hmem : M * G₁ - F * F₁ ∈ Q :=
    hle (mem_blowUpOf_of_isMultiHomog (IsWeightedHomogeneous.sub
      (IsWeightedHomogeneous.mul hM hG₁) (IsWeightedHomogeneous.mul hF hF₁)) h0)
  rw [Submodule.sub_mem_iff_left _ (Q.mul_mem_right F₁ hFQ)] at hmem
  exact (hQ.mem_or_mem hmem).elim hMQ hG₁Q
end GroundTheory.Heights₂.Heights.NumbersDVR
