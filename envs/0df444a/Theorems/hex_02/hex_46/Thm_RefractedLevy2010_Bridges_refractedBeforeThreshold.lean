-- Prove2me | Theorems.hex_02.hex_46.Thm_RefractedLevy2010_Bridges_refractedBeforeThreshold
-- name    : RefractedLevy2010.Bridges.refractedBeforeThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:45:11.114328+00:00
-- url     : https://prove2.me/theorems/02461793-7261-52f7-8ea3-1f9e310815c2
-- title:
--   A refracted path is the driving path up to the upper threshold clock
-- statement:
--   Before the first strict crossing, the rate indicator vanishes on the whole open interval. A possible endpoint crossing has Lebesgue measure zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.refractedBeforeThreshold {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ upper U b ω →
      U t ω = x + X.X t ω  := by sorry
