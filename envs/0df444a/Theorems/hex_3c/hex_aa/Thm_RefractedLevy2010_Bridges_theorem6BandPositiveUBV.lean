-- Prove2me | Theorems.hex_3c.hex_aa.Thm_RefractedLevy2010_Bridges_theorem6BandPositiveUBV
-- name    : RefractedLevy2010.Bridges.theorem6BandPositiveUBV
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:01:27.854707+00:00
-- url     : https://prove2.me/theorems/3caaea5f-24fd-5fb4-944e-54b6a5e45b11
-- title:
--   Positive-discount band resolvent for an unbounded-variation driver
-- statement:
--   Prove the exact positive-discount killed occupation density for an unbounded-variation driver and a refraction threshold strictly below the upper barrier. The boundary threshold and vanishing discount are proved independently.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Theorem 6(i).

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.Bridges.theorem6BandPositiveUBV
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b < a) (hUBV : ¬ X.BoundedVariation) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity W V δ b a x) := by sorry
