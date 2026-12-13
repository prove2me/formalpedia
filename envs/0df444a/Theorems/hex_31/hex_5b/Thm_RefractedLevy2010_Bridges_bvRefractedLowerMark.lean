-- Prove2me | Theorems.hex_31.hex_5b.Thm_RefractedLevy2010_Bridges_bvRefractedLowerMark
-- name    : RefractedLevy2010.Bridges.bvRefractedLowerMark
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:46:10.572337+00:00
-- url     : https://prove2.me/theorems/315b81f0-fc82-5599-b7d9-57a0dab3af47
-- title:
--   Weighted bounded-variation lower mark at the refraction threshold
-- statement:
--   Use the shifted driver until lower crossing, the exact classical overshoot identity, and the scale derivative convolution.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 750000

theorem RefractedLevy2010.Bridges.bvRefractedLowerMark {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕) (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (hb : 0 ≤ b) (hbx : b ≤ x) (hxa : x ≤ a) (hba : b < a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    (∫ ω, if lower U b ω < upper U a ω then
      Real.exp (-q*(lower U b ω).toReal)*W (U (lower U b ω).toNNReal ω) else 0 ∂P) =
      w W V δ b x 0 - V (x-b)/V (a-b)*w W V δ b a 0  := by sorry
