-- Prove2me | Theorems.hex_31.hex_17.Thm_RefractedLevy2010_Bridges_bvBandBoundaryCases
-- name    : RefractedLevy2010.Bridges.bvBandBoundaryCases
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:06:59.364935+00:00
-- url     : https://prove2.me/theorems/31175c2d-6e85-55c9-8c69-3b3856f7d60a
-- title:
--   Exact bounded-variation band resolvent with refraction at either endpoint
-- statement:
--   Use the shifted classical band when the threshold is zero; use the unshifted classical band when the threshold is the upper barrier.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 850000

theorem RefractedLevy2010.Bridges.bvBandBoundaryCases {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a) (hba : 0 ≤ b ∧ b ≤ a) (hBoundary : b = 0 ∨ b = a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity W V δ b a x)  := by sorry
