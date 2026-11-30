-- Prove2me | Theorems.hex_39.hex_62.Thm_GlobalTheory_identity_of_localForm_halfPlane
-- name    : GlobalTheory.identity_of_localForm_halfPlane
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:24.713425+00:00
-- url     : https://prove2.me/theorems/39623b37-b009-401f-9413-505d40de3395
-- title:
--   Global Theory: identity of local Form half Plane
-- statement:
--   The Global Theory construction uses the identity of local Form half Plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicIdentityContinuation.lean#L22-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicIdentityContinuation.lean#L22-L45

import Mathlib
import Definitions.hex_47.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicIdentityContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory

theorem GlobalTheory.identity_of_localForm_halfPlane : ∀ (f₁ f₂ : ℂ → ℂ) (c : ℝ),
    (∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → ℂ), U ∈ 𝓝 s₀ ∧ (∀ s ∈ U, s ≠ s₀ → Hol s = (s - s₀) ^ k * f₁ s) ∧
      DifferentiableOn ℂ Hol U) →
    (∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → ℂ), U ∈ 𝓝 s₀ ∧ (∀ s ∈ U, s ≠ s₀ → Hol s = (s - s₀) ^ k * f₂ s) ∧
      DifferentiableOn ℂ Hol U) →
    (∀ s : ℂ, c < s.re → f₁ s = f₂ s) → ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, f₁ s = f₂ s := by sorry
