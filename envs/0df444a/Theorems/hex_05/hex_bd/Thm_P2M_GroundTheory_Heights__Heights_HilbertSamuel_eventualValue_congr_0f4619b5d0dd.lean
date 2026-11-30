-- Prove2me | Theorems.hex_05.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventualValue_congr_0f4619b5d0dd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventualValue_congr_0f4619b5d0dd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:42:14.277704+00:00
-- url     : https://prove2.me/theorems/05bdb73f-8eb1-5aad-9b6a-2f5f91e517cc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel eventual Value congr 0f4619b5d0dd: P2 M Ground Theory Heights  Heights Hilbert Samuel eventual Value congr 0f4619b5d0dd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel eventual Value congr 0f4619b5d0dd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel eventual Value congr 0f4619b5d0dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L99-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L99-L108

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventualValue_congr_0f4619b5d0dd {f g : (K → ℤ) → ℤ} (h : f =ᶠ[atTop] g) : eventualValue f = eventualValue g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«eventualValue_congr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_eventualValue_congr_0f4619b5d0dd
