-- Prove2me | Theorems.hex_3f.hex_42.Thm_RefractedLevy2010_Bridges_theorem4Lower
-- name    : RefractedLevy2010.Bridges.theorem4Lower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:51:46.403669+00:00
-- url     : https://prove2.me/theorems/3f42e9a8-d289-5f5c-a5b5-d0175ce63aaf
-- title:
--   Discounted two-sided lower exit for refracted Lévy processes
-- statement:
--   The lower exit identity of Theorem 4, retaining both variation regimes, strict passage clocks and all original endpoints.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Theorem 4.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.Bridges.theorem4Lower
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
    (hb : 0 ≤ b) (hba : b ≤ a) :
    exitValue P q (lower U 0) {ω | lower U 0 ω < upper U a ω} =
      z W V q δ b x - z W V q δ b a / w W V δ b a 0 * w W V δ b x 0 := by sorry
