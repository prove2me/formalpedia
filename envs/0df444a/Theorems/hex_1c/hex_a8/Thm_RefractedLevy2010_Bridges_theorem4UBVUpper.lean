-- Prove2me | Theorems.hex_1c.hex_a8.Thm_RefractedLevy2010_Bridges_theorem4UBVUpper
-- name    : RefractedLevy2010.Bridges.theorem4UBVUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:51:46.314351+00:00
-- url     : https://prove2.me/theorems/1ca84e51-8ae1-5071-9099-6db5878b2104
-- title:
--   Unbounded-variation upper exit for refracted Lévy processes
-- statement:
--   The upper exit ratio of Theorem 4 in the unbounded-variation regime, with the exact strict passage clocks, boundary and zero-discount cases.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Theorem 4.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.Bridges.theorem4UBVUpper
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a) (hUBV : ¬ X.BoundedVariation) :
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ b x 0 / w W V δ b a 0 := by sorry
