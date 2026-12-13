-- Prove2me | Theorems.hex_3f.hex_5a.Thm_RefractedLevy2010_Bridges_classicalBandDensity
-- name    : RefractedLevy2010.Bridges.classicalBandDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:27:32.883311+00:00
-- url     : https://prove2.me/theorems/3f5afff0-db51-5e0d-91ba-781cdb0ec8d1
-- title:
--   Exact classical two-sided killed occupation density
-- statement:
--   Transfer the full path law and strict passage clocks to the Chapter 8 model. Tonelli converts occupation to the source time-first formula, whose density is nonnegative at all nonnegative discounts.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.classicalBandDensity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) :
    ∀ x ∈ Icc 0 a, let U := baseProcess X x
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
        (baseDensity W a x)  := by sorry
