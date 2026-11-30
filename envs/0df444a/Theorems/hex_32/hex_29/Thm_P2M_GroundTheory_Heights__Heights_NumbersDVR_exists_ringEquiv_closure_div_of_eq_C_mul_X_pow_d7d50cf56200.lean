-- Prove2me | Theorems.hex_32.hex_29.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_ringEquiv_closure_div_of_eq_C_mul_X_pow_d7d50cf56200
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_ringEquiv_closure_div_of_eq_C_mul_X_pow_d7d50cf56200
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:32.941985+00:00
-- url     : https://prove2.me/theorems/3229c3a2-10e1-594e-8092-aee4304d2b7e
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR exists ring Equiv closure div of eq C mul X pow d7d50cf56200: P2 M Ground Theory Heights  Heights Numbers DVR exists ring Equiv closure div of eq C mul
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR exists ring Equiv closure div of eq C mul X pow d7d50cf56200 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR exists ring Equiv closure div of eq C mul X pow d7d50cf56200 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingIso.lean#L18-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingIso.lean#L18-L65

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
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
variable {D A : Type*} [CommRing D] [IsDomain D] [CommRing A] [IsDomain A]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_ringEquiv_closure_div_of_eq_C_mul_X_pow_d7d50cf56200 (θ : A →+* Polynomial D)
    (hθ : Function.Injective θ) {I : Type*} (f g : I → A) (a c : I → D) (n : I → ℕ)
    (hf : ∀ i, θ (f i) = Polynomial.C (a i) * Polynomial.X ^ n i)
    (hg : ∀ i, θ (g i) = Polynomial.C (c i) * Polynomial.X ^ n i)
    (s₁ : Subring (FractionRing A)) (s₂ : Subring (FractionRing D))
    (h₁ : s₁ = Subring.closure (Set.range fun i =>
        algebraMap A (FractionRing A) (f i) / algebraMap A (FractionRing A) (g i)))
    (h₂ : s₂ = Subring.closure (Set.range fun i =>
        algebraMap D (FractionRing D) (a i) / algebraMap D (FractionRing D) (c i))) :
    ∃ φ : s₁ ≃+* s₂, ∀ i (hi : algebraMap A (FractionRing A) (f i) / algebraMap A (FractionRing A) (g i) ∈ s₁),
      (φ ⟨_, hi⟩ : FractionRing D) =
        algebraMap D (FractionRing D) (a i) / algebraMap D (FractionRing D) (c i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«exists_ringEquiv_closure_div_of_eq_C_mul_X_pow» := P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_ringEquiv_closure_div_of_eq_C_mul_X_pow_d7d50cf56200
