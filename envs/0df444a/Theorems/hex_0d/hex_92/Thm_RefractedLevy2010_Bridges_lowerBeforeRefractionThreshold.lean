-- Prove2me | Theorems.hex_0d.hex_92.Thm_RefractedLevy2010_Bridges_lowerBeforeRefractionThreshold
-- name    : RefractedLevy2010.Bridges.lowerBeforeRefractionThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:44:40.936271+00:00
-- url     : https://prove2.me/theorems/0d92ac19-012e-583e-a68b-3b401d589f13
-- title:
--   A lower exit before the refraction threshold agrees with the original process
-- statement:
--   A strict lower crossing before the common upper clock is witnessed by an actual earlier time. The two paths coincide at every such time.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal

theorem RefractedLevy2010.Bridges.lowerBeforeRefractionThreshold {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x c : ℝ) (hδ : 0 ≤ δ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, (lower U c ω < upper U b ω ↔
      lower (baseProcess X x) c ω < upper (baseProcess X x) b ω)  := by sorry
