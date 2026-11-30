-- Prove2me | Theorems.hex_21.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_prime_eq_of_isLocalization_atPrime_1fcc8a0794c2
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_prime_eq_of_isLocalization_atPrime_1fcc8a0794c2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:10:45.089716+00:00
-- url     : https://prove2.me/theorems/216a5242-a671-5d84-8c9c-2d8c2b705799
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR prime eq of is Localization at Prime 1fcc8a0794c2: P2 M Ground Theory Heights  Heights Numbers DVR prime eq of is Localization at Prime 1fcc8a0794c2
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR prime eq of is Localization at Prime 1fcc8a0794c2 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR prime eq of is Localization at Prime 1fcc8a0794c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocMax.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocMax.lean#L36-L45

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_6c.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocMax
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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_prime_eq_of_isLocalization_atPrime_1fcc8a0794c2 {F : Type*} [Field F] {B R : Subring F} (h : B ≤ R)
    (𝔭₁ 𝔭₂ : Ideal B) [𝔭₁.IsPrime] [𝔭₂.IsPrime]
    (hl₁ : letI := (Subring.inclusion h).toAlgebra; IsLocalization.AtPrime R 𝔭₁)
    (hl₂ : letI := (Subring.inclusion h).toAlgebra; IsLocalization.AtPrime R 𝔭₂) : 𝔭₁ = 𝔭₂ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«prime_eq_of_isLocalization_atPrime» := P2M_GroundTheory_Heights__Heights_NumbersDVR_prime_eq_of_isLocalization_atPrime_1fcc8a0794c2
