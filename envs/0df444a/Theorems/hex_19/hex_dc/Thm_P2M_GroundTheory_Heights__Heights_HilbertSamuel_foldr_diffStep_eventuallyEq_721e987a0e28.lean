-- Prove2me | Theorems.hex_19.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_foldr_diffStep_eventuallyEq_721e987a0e28
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_foldr_diffStep_eventuallyEq_721e987a0e28
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:42:20.208283+00:00
-- url     : https://prove2.me/theorems/19dcf459-ef1a-5a57-8cea-7f7aedb6188e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel foldr diff Step eventually Eq 721e987a0e28: P2 M Ground Theory Heights  Heights Hilbert Samuel foldr diff Step eventually Eq 721e987a0e28
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel foldr diff Step eventually Eq 721e987a0e28 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel foldr diff Step eventually Eq 721e987a0e28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L87-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L87-L95

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
variable [Fintype K] [∀ k, Fintype (ι k)]
omit [DecidableEq K] [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_foldr_diffStep_eventuallyEq_721e987a0e28 {h₁ h₂ : (K → ℤ) → ℤ} (h : h₁ =ᶠ[atTop] h₂) (l : List (K → ℤ)) :
    l.foldr diffStep h₁ =ᶠ[atTop] l.foldr diffStep h₂ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«foldr_diffStep_eventuallyEq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_foldr_diffStep_eventuallyEq_721e987a0e28
