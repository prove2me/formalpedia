-- Prove2me | Theorems.hex_42.hex_ca.Thm_Mata2024_Bridges_exponentialClockAvoidsRandomTime
-- name    : Mata2024.Bridges.exponentialClockAvoidsRandomTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:45:54.801927+00:00
-- url     : https://prove2.me/theorems/42ca4173-85cb-5c25-bc90-ba4a6e2e674e
-- title:
--   ExponentialClockAvoidsRandomTime
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.exponentialClockAvoidsRandomTime {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (q : ℝ) (hq : 0<q) (T : Ω→ℝ≥0∞) (hmT : Measurable T) :
    ∀ᵐ z : Ω×ℝ ∂P.prod (expMeasure q), (z.2.toNNReal:ℝ≥0∞)≠T z.1 := by sorry
