-- Prove2me | Theorems.hex_41.hex_35.Thm_RefractedLevy2010_Bridges_canonicalFullPathDriver
-- name    : RefractedLevy2010.Bridges.canonicalFullPathDriver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:44:03.319674+00:00
-- url     : https://prove2.me/theorems/41350fff-be42-5f5d-8020-9919496a2d15
-- title:
--   Canonical spectrally negative Lévy path driver
-- statement:
--   Push the original law to its càdlàg path space, and transfer independent increments and their transforms.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open AvramDividend.Classical MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.canonicalFullPathDriver {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (S : Set (ℝ≥0 → ℝ)) (hX : ∀ ω, (fun t => X.X t ω) ∈ S)
    (h0 : ∀ z ∈ S, z 0 = 0)
    (hR : ∀ z ∈ S, ∀ t, ContinuousWithinAt z (Ici t) t)
    (hL : ∀ z ∈ S, ∀ t > 0, ∃ l, Tendsto z (𝓝[<] t) (𝓝 l))
    (hJ : ∀ z ∈ S, ∀ t l, 0 < t → Tendsto z (𝓝[<] t) (𝓝 l) → z t ≤ l) :
    ∃ (Q : Measure S) (𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace S))
      (Y : SpectrallyNegativeLevy Q 𝓖),
      Y.ψ = X.ψ ∧ Y.drift = X.drift ∧ (Y.BoundedVariation ↔ X.BoundedVariation) ∧
      (∀ t z, Y.X t z = z.1 t) ∧
      ∃ J : Ω → S, Measurable J ∧ Q = P.map J ∧ (∀ t ω, Y.X t (J ω) = X.X t ω)  := by sorry
