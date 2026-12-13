-- Prove2me | Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
-- name    : RefractedLevy2010.Bridges.subtractDeterministicDrift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:01:13.750616+00:00
-- url     : https://prove2.me/theorems/3e4926e2-91cd-5cef-a129-a0d0398ce74a
-- title:
--   Deterministic drift shift of a spectrally negative Lévy process
-- statement:
--   Subtracting a deterministic linear drift preserves the exact filtered Lévy model, Gaussian coefficient and jump measure, and subtracts the corresponding linear term from the exponent and bounded-variation drift.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.subtractDeterministicDrift {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (δ : ℝ) :
    ∃ Y : SpectrallyNegativeLevy P 𝓕,
      (∀ t ω, Y.X t ω = X.X t ω - δ * (t : ℝ)) ∧
      Y.σ = X.σ ∧ Y.ν = X.ν ∧
      (∀ θ, Y.ψ θ = X.ψ θ - δ*θ) ∧ Y.drift = X.drift - δ  := by sorry
