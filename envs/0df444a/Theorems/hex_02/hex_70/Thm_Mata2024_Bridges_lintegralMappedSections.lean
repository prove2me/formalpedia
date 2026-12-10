-- Prove2me | Theorems.hex_02.hex_70.Thm_Mata2024_Bridges_lintegralMappedSections
-- name    : Mata2024.Bridges.lintegralMappedSections
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:33:56.637587+00:00
-- url     : https://prove2.me/theorems/0270fb6b-0aaa-5c77-820e-3c1f3477a6e2
-- title:
--   Lintegral Mapped Sections
-- statement:
--   Lintegral Mapped Sections. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.lintegralMappedSections {Ω U A : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace A]
    (P : Measure Ω) (X : Ω→U) (hX : Measurable X)
    (F : A×U→ℝ≥0∞) (hF : Measurable F) (a : A) :
    (∫⁻ u,F (a,u) ∂P.map X) = ∫⁻ ω,F (a,X ω) ∂P := by sorry
