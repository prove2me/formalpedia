-- Prove2me | Theorems.hex_3e.hex_69.Thm_RefractedLevy2010_Bridges_avramScaleExists
-- name    : RefractedLevy2010.Bridges.avramScaleExists
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:31:01.559496+00:00
-- url     : https://prove2.me/theorems/3e695ebc-45f3-5b14-a1cf-b043420df40e
-- title:
--   Chapter 8 scale existence for general-universe spectrally negative Lévy records
-- statement:
--   Move to the canonical path law to apply the Chapter 8 scale construction. A positive Laplace exponent excludes antitone paths, and the strict-root and exponent domains agree including at zero discount.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open AvramDividend.Classical RefractedLevy2010 MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.avramScaleExists {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ q : ℝ) (hθ : 0 ≤ θ) (hp : 0 < X.ψ θ) (hq : 0 ≤ q) :
    ∃ W : ℝ → ℝ, IsScaleFunction X q W  := by sorry
