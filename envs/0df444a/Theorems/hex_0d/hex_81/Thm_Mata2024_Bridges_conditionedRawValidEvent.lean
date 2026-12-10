-- Prove2me | Theorems.hex_0d.hex_81.Thm_Mata2024_Bridges_conditionedRawValidEvent
-- name    : Mata2024.Bridges.conditionedRawValidEvent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:35:54.784836+00:00
-- url     : https://prove2.me/theorems/0d81e5fc-f8c6-519d-bd5a-0ad1527ef245
-- title:
--   Conditioned Raw Valid Event
-- statement:
--   Conditioned Raw Valid Event. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.conditionedRawValidEvent {Ω A U : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace U]
    (P : Measure Ω) (T : Set Ω)
    (μ : Measure A) (ν : Measure U) [SFinite ν]
    (X : Ω→A×U) (hX : Measurable X) (hLaw : (P.restrict T).map X = μ.prod ν)
    (K : Set (A×U)) (hmK : MeasurableSet K)
    (h : ∀ᵐ ω ∂P.restrict T, X ω ∈ K) :
    ∀ᵐ a ∂μ, ∀ᵐ u ∂ν, (a,u) ∈ K := by sorry
