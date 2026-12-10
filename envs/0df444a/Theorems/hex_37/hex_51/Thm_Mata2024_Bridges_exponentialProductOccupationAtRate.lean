-- Prove2me | Theorems.hex_37.hex_51.Thm_Mata2024_Bridges_exponentialProductOccupationAtRate
-- name    : Mata2024.Bridges.exponentialProductOccupationAtRate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:35:58.774513+00:00
-- url     : https://prove2.me/theorems/37513cd0-4e5a-52a6-ab3b-ae7a5ac67701
-- title:
--   exponentialProductOccupationAtRate
-- statement:
--   Integration against an independent exponential time is the rate times discounted Lebesgue occupation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.exponentialProductOccupationAtRate {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (α : ℝ) (hα : 0<α) (g : Ω×ℝ → ℝ)
    (hg : Measurable g) (hI : Integrable g (P.prod (expMeasure α))) :
    (∫ z, g z ∂P.prod (expMeasure α)) =
      α * (∫ ω, ∫ t in Ici (0:ℝ), Real.exp (-α*t)*g (ω,t) ∂volume ∂P) := by sorry
