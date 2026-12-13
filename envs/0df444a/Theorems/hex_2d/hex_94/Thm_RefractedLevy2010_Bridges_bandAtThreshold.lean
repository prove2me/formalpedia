-- Prove2me | Theorems.hex_2d.hex_94.Thm_RefractedLevy2010_Bridges_bandAtThreshold
-- name    : RefractedLevy2010.Bridges.bandAtThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:03:12.80503+00:00
-- url     : https://prove2.me/theorems/2d9425b8-6fd1-5941-aa4d-e21485e35502
-- title:
--   Exact classical band density when the upper barrier is the refraction threshold
-- statement:
--   Transfer the genuine killed occupation along the matching paths and identify the density off the Lebesgue-null upper edge.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.bandAtThreshold {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ x a q : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q)
    (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ a x U) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω)) (bandDensity W V δ a a x)  := by sorry
