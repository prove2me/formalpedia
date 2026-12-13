-- Prove2me | Theorems.hex_0f.hex_a2.Thm_RefractedLevy2010_Bridges_bvScaleInteriorLipschitz
-- name    : RefractedLevy2010.Bridges.bvScaleInteriorLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:03:15.137892+00:00
-- url     : https://prove2.me/theorems/0fa28ac2-49f0-5ddc-bc6e-35783be99962
-- title:
--   The bounded-variation scale function is locally Lipschitz at positive levels
-- statement:
--   The upward exit comparison makes logarithmic secant increments decrease as the start increases. Exponentiation on a compact interval transfers the resulting Lipschitz bound.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.bvScaleInteriorLipschitz {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    (hBV : X.BoundedVariation) (hd : 0 < X.drift) (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ≥0, LipschitzOnWith K W (Icc a b)  := by sorry
