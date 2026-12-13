-- Prove2me | Theorems.hex_3b.hex_58.Thm_RefractedLevy2010_Bridges_measurableDerivativeDrivenFamily
-- name    : RefractedLevy2010.Bridges.measurableDerivativeDrivenFamily
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:44:03.614304+00:00
-- url     : https://prove2.me/theorems/3b587cec-bf32-5172-b9af-79a48517a336
-- title:
--   Measurable hard-feedback family on a full-measure set
-- statement:
--   Use monotone smooth-feedback limits and the positive derivative on every good driver.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.measurableDerivativeDrivenFamily {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x d : ℝ) (hδ : 0 ≤ δ) (hd : δ < d)
    (hD : ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasDerivAt (fun t => X.X t.toNNReal ω) d t) :
    ∃ U : ℝ≥0 → Ω → ℝ, Regular U ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = x+X.X t ω -
        δ*(∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0))  := by sorry
