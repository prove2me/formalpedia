-- Prove2me | Theorems.hex_28.hex_c5.Thm_RefractedLevy2010_Bridges_bvBandPositiveInterior
-- name    : RefractedLevy2010.Bridges.bvBandPositiveInterior
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:06:54.090261+00:00
-- url     : https://prove2.me/theorems/28c57583-5ed9-5eb9-8842-36cf44a2b6b4
-- title:
--   Exact bounded-variation band resolvent at positive discount and an interior refraction threshold
-- statement:
--   Solve the checked Markov restart recurrences using the exact translated jump marks, and identify the nonnegative density on arbitrary Borel tests.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem RefractedLevy2010.Bridges.bvBandPositiveInterior {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 < q)
    (hb : 0 < b) (hba : b < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity W V δ b a x)  := by sorry
