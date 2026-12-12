-- Prove2me | Theorems.hex_34.hex_55.Thm_ExPostPrivacy_reverse_optional
-- name    : ExPostPrivacy.reverse_optional
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:33:48.597916+00:00
-- url     : https://prove2.me/theorems/3455bc3a-b000-5ed4-8186-622b88a5c080
-- title:
--   Optional sampling for nonnegative continuous reverse martingales
-- statement:
--   Let a nonnegative process have almost surely continuous paths on strictly positive times. At each such time assume it is integrable with common mean C and adapted to the future of a measurable process. Suppose its earlier and later integrals agree on all events measurable in that later future. Then sampling at any almost surely positive reverse stopping time yields an integrable random variable with expectation at most C.
-- source:
--   Supporting theorem for Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 6.1. General positive-time sampling step.

import Definitions.hex_28.hex_07.Def_ExPostPrivacy_Martingales

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem reverse_optional {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (X : ℝ≥0 → Ω → ℝ) (C : ℝ)
    (hn : ∀ t : ℝ≥0, 0 < t → ∀ w, 0 ≤ X t w)
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t => X t w) (Set.Ioi 0))
    (hx : ∀ t : ℝ≥0, 0 < t → Measurable[reverseField B t] (X t) ∧
      Integrable (X t) μ ∧ (∫ w, X t w ∂μ) = C ∧
      ∀ s : ℝ≥0, 0 < s → s < t → ∀ A : Set Ω, MeasurableSet[reverseField B t] A →
        (∫ w in A, X s w ∂μ) = ∫ w in A, X t w ∂μ)
    (T : Ω → ℝ≥0) (hT : reverseStop B T) (hp : ∀ᵐ w ∂μ, 0 < T w) :
    Integrable (fun w => X (T w) w) μ ∧ (∫ w, X (T w) w ∂μ) ≤ C := by sorry

end ExPostPrivacy
