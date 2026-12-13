-- Prove2me | Theorems.hex_05.hex_6b.Thm_RefractedLevy2010_Bridges_refractedSpatialShift
-- name    : RefractedLevy2010.Bridges.refractedSpatialShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:46:38.182917+00:00
-- url     : https://prove2.me/theorems/056bd03d-831e-57ff-b753-d328ea83bd03
-- title:
--   Spatial translations preserve refraction, strict passage, and occupation
-- statement:
--   Translate initial value, refraction threshold and tested levels by the same constant. The rate is unchanged, and occupation sets transform by inverse image.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.refractedSpatialShift {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x c : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    let V : ℝ≥0 → Ω → ℝ := fun t ω => U t ω + c
    IsSolution X δ (b+c) (x+c) V ∧
      (∀ a, upper V (a+c) = upper U a ∧ lower V (a+c) = lower U a) ∧
      ∀ q (T : Ω → ℝ≥0∞) (B : Set ℝ),
        occupation P V q T B = occupation P U q T ((fun y => y+c) ⁻¹' B)  := by sorry
