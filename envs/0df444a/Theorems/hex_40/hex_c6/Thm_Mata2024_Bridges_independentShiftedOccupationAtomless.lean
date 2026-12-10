-- Prove2me | Theorems.hex_40.hex_c6.Thm_Mata2024_Bridges_independentShiftedOccupationAtomless
-- name    : Mata2024.Bridges.independentShiftedOccupationAtomless
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:14:31.328507+00:00
-- url     : https://prove2.me/theorems/40c6bbbd-05fd-5878-b095-df7e24552ffc
-- title:
--   Independent Shifted Occupation Atomless
-- statement:
--   Independent Shifted Occupation Atomless. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology ProbabilityTheory
set_option autoImplicit false

theorem Mata2024.Bridges.independentShiftedOccupationAtomless {Ω U T : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure T) [SFinite μ]
    (A : Ω→ℝ) (Y : Ω→U) (hmA : Measurable A) (hmY : Measurable Y) (hInd : A ⟂ᵢ[P] Y)
    (G : U×T→ℝ) (hmG : Measurable G)
    (hG : ∀ a : ℝ, ((P.map Y).prod μ) {z | G z = a} = 0) (a : ℝ) :
    ∀ᵐ z ∂P.prod μ, A z.1-G (Y z.1,z.2) ≠ a := by sorry
