-- Prove2me | Theorems.hex_3e.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_hilbFn_radical_eq_offBlocks_d1ba1c1c903a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_hilbFn_radical_eq_offBlocks_d1ba1c1c903a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:42:25.574522+00:00
-- url     : https://prove2.me/theorems/3eddc68c-3666-550c-b903-ac439b53041c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel hilb Fn radical eq off Blocks d1ba1c1c903a: P2 M Ground Theory Heights  Heights Hilbert Samuel hilb Fn radical eq off Blocks d1ba1c1c903a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel hilb Fn radical eq off Blocks d1ba1c1c903a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel hilb Fn radical eq off Blocks d1ba1c1c903a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IntNumOffBlocks.lean#L74-L83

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_hilbFn_radical_eq_offBlocks_d1ba1c1c903a (I : Ideal (MvPolynomial (Σ k, ι k) ℂ)) {m : K → ℤ} (hm : ∀ k, 1 ≤ m k) :
    hilbFn I.radical m = hilbFn (vanishingIdeal ℂ (zeroLocus ℂ I ∩ {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0})) m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«hilbFn_radical_eq_offBlocks» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_hilbFn_radical_eq_offBlocks_d1ba1c1c903a
