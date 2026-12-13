-- Prove2me | Theorems.hex_01.hex_13.Thm_RefractedLevy2010_Bridges_adaptedOfRefractedEquation
-- name    : RefractedLevy2010.Bridges.adaptedOfRefractedEquation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:27:18.317021+00:00
-- url     : https://prove2.me/theorems/0113d029-0d33-5b8f-8c17-166db39feb94
-- title:
--   Adaptedness of any jointly regular solution of the refraction equation
-- statement:
--   At a fixed horizon, build approximants from a capped driving path and jointly measurable Picard iterates for Lipschitz feedback ramps. Stability yields convergence to the given solution, and filtration completeness covers the null exception.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.adaptedOfRefractedEquation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (heq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = x + X.X t ω - δ *
      ∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0) :
    Adapted 𝓕 U  := by sorry
