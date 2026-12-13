-- Prove2me | Theorems.hex_15.hex_d6.Thm_RefractedLevy2010_Bridges_classicalInnerMarkConvolution
-- name    : RefractedLevy2010.Bridges.classicalInnerMarkConvolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:10:16.356337+00:00
-- url     : https://prove2.me/theorems/15d66018-ec22-5c32-a80d-e610e5cf930b
-- title:
--   Appendix jump marks at the classical inner boundary
-- statement:
--   Apply the exact two-sided overshoot identity at the lower endpoint. The scale function vanishes on negative arguments in the killed density, leaving a single convolution.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.classicalInnerMarkConvolution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (m t : ℝ) (hm : 0 ≤ m) (ht : 0 < t) :
    let U := baseProcess X 0
    let L := lower U 0
    let H := upper U t
    (∫ ω, if L ω < H ω then Real.exp (-q*(L ω).toReal)*W (m+U (L ω).toNNReal ω) else 0 ∂P) =
      (W 0/W t) * (∫ s in Ioc (0 : ℝ) t, (∫ y in Iio (-s), W (s+y+m) ∂X.ν)*W (t-s))  := by sorry
