-- Prove2me | Theorems.hex_3a.hex_01.Thm_RefractedLevy2010_Bridges_bvAboveShiftedExit
-- name    : RefractedLevy2010.Bridges.bvAboveShiftedExit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:22:36.571995+00:00
-- url     : https://prove2.me/theorems/3a0109ea-65e5-587e-8947-e24a978b5dba
-- title:
--   Exact upper exit before the refraction threshold for bounded variation
-- statement:
--   The reserve follows the shifted driver until it crosses the threshold downwards. Its upper exit before this time is the classical two-sided scale ratio of that shifted driver.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.bvAboveShiftedExit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q) (V : ℝ → ℝ)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : b < a) (hxa : x ≤ a) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U b ω} = V (x-b)/V (a-b)  := by sorry
