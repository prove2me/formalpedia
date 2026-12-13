-- Prove2me | Theorems.hex_39.hex_89.Thm_RefractedLevy2010_Bridges_refractionAboveWithNoAtom
-- name    : RefractedLevy2010.Bridges.refractionAboveWithNoAtom
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:27:01.000768+00:00
-- url     : https://prove2.me/theorems/39893089-85f3-5e1a-a7b4-ab9901c4a9be
-- title:
--   Refraction follows the shifted driver above its threshold before crossing
-- statement:
--   A path spending no time at the threshold accrues the full debit rate until the first lower passage.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model


open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.refractionAboveWithNoAtom {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) (hAtom : ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), U t.toNNReal ω ≠ b) :
    ∀ᵐ ω ∂P, (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), U t.toNNReal ω ≠ b) ∧
      (∀ t : ℝ≥0, x+X.X t ω-δ*(t : ℝ) ≤ U t ω) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ lower U b ω → U t ω = x+X.X t ω-δ*(t : ℝ)  := by sorry
