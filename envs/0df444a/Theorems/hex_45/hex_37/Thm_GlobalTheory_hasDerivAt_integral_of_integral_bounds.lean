-- Prove2me | Theorems.hex_45.hex_37.Thm_GlobalTheory_hasDerivAt_integral_of_integral_bounds
-- name    : GlobalTheory.hasDerivAt_integral_of_integral_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:27:24.876812+00:00
-- url     : https://prove2.me/theorems/4537a365-aa34-4b64-8a07-2509b7a22620
-- title:
--   Global Theory: has Deriv At integral of integral bounds
-- statement:
--   The Global Theory construction uses the has Deriv At integral of integral bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtIntegralDominatedFamily.lean#L145-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtIntegralDominatedFamily.lean#L145-L189

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
open Set Filter Topology

theorem GlobalTheory.hasDerivAt_integral_of_integral_bounds {α : Type} [MeasurableSpace α] (μ : Measure α)
    (F F₁ F₂ : ℝ → α → ℂ) (B : ℝ)
    (h1 : ∀ x s, HasDerivAt (fun r => F r x) (F₁ s x) s)
    (h2 : ∀ x s, HasDerivAt (fun r => F₁ r x) (F₂ s x) s)
    (i0 : ∀ s, Integrable (F s) μ) (i1 : ∀ s, Integrable (F₁ s) μ)
    (i2 : ∀ s, Integrable (F₂ s) μ)
    (_b1 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∫ x, ‖F₁ s x‖ ∂μ ≤ B)
    (b2 : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∫ x, ‖F₂ s x‖ ∂μ ≤ B) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, F₁ 0 x ∂μ) 0 := by sorry
