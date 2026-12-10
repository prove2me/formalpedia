-- Prove2me | Theorems.hex_01.hex_21.Thm_Mata2024_Bridges_drawdownCountableAvoidance
-- name    : Mata2024.Bridges.drawdownCountableAvoidance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:14:56.276767+00:00
-- url     : https://prove2.me/theorems/01216903-b973-594a-8b81-b096cfda21a9
-- title:
--   Drawdown Countable Avoidance
-- statement:
--   Drawdown Countable Avoidance. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.drawdownCountableAvoidance {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (μ : Measure T) [SFinite μ]
    (D : Ω×T→ℝ) (hmD : Measurable D)
    (h : ∀ a : ℝ, ∀ᵐ ω ∂P, ∀ᵐ t ∂μ,D (ω,t) ≠ a)
    (f : ℝ→ℝ) (hF : Monotone f) (b : ℝ) :
    ∀ᵐ z ∂P.prod μ, ContinuousAt f (b-D z) := by sorry
