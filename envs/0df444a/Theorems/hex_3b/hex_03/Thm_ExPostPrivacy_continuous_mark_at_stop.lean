-- Prove2me | Theorems.hex_3b.hex_03.Thm_ExPostPrivacy_continuous_mark_at_stop
-- name    : ExPostPrivacy.continuous_mark_at_stop
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:40:53.430937+00:00
-- url     : https://prove2.me/theorems/3b03d298-2e49-5783-842a-9cae24797f94
-- title:
--   Independent continuous marks at stopping times
-- statement:
--   Let a jointly measurable family of marks indexed by time have almost surely continuous paths before time one. Each mark takes values in a product of finite-dimensional real spaces with the product sigma algebra. Suppose that at each deterministic time before one the mark has a common law and is independent of the observed process through that time. Then the mark evaluated at any stopping time strictly below one almost surely has that same law and is independent of stopped events.
-- source:
--   General stopping-time extension needed for Whitehouse et al. https://arxiv.org/pdf/2206.07234 Appendix B, Lemma B.3.

import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem continuous_mark_at_stop {d k : ℕ} {Ω I : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (hp : IsProbabilityMeasure μ) (X : ℝ≥0 → Ω → Vec d)
    (R : ℝ≥0 → Ω → I → Vec k) (ν : Measure (I → Vec k))
    (hm : Measurable (Function.uncurry R))
    (hc : ∀ᵐ w ∂μ, ContinuousOn (fun t => R t w) (Set.Iio 1))
    (hi : ∀ t : ℝ≥0, t < 1 → ∀ E : Set Ω, MeasurableSet E →
      MeasurableSet[bridgeField X t] E → ∀ S : Set (I → Vec k), MeasurableSet S →
      μ (E ∩ (R t ⁻¹' S)) = μ E * ν S)
    (τ : Ω → ℝ≥0) (ht : bridgeStop X τ) (hlt : ∀ᵐ w ∂μ, τ w < 1) :
    ∀ E : Set Ω, stoppedEvent X τ E → ∀ S : Set (I → Vec k), MeasurableSet S →
      μ (E ∩ ((fun w => R (τ w) w) ⁻¹' S)) = μ E * ν S := by sorry

end ExPostPrivacy
