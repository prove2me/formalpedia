-- Prove2me | Theorems.hex_0d.hex_4e.Thm_RefractedLevy2010_Bridges_upperExitAtThreshold
-- name    : RefractedLevy2010.Bridges.upperExitAtThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:08:33.079101+00:00
-- url     : https://prove2.me/theorems/0d4ec693-2459-5f4e-b86f-d9ec280e065a
-- title:
--   Classical upper exit when upper barrier equals refraction threshold
-- statement:
--   Transfer the exact upper-before-lower event and clock up to the threshold; finite ties are impossible and the scale ratio reduces to the classical one.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.upperExitAtThreshold {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q a x : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q)
    (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ a x U) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ a x 0 / w W V δ a a 0  := by sorry
