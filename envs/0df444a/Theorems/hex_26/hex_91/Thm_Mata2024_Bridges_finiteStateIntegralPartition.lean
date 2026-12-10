-- Prove2me | Theorems.hex_26.hex_91.Thm_Mata2024_Bridges_finiteStateIntegralPartition
-- name    : Mata2024.Bridges.finiteStateIntegralPartition
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:11:58.58558+00:00
-- url     : https://prove2.me/theorems/2691d4a4-b9d6-5c8c-9b22-26f8adcf4c82
-- title:
--   Integral partition by finite states
-- statement:
--   Partition a nonnegative integral over its disjoint measurable state fibers.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.finiteStateIntegralPartition {Ω E : Type} [MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    (P : Measure Ω) (Z : Ω → E) (hZ : ∀ i, MeasurableSet {ω | Z ω = i})
    (f : Ω → ℝ≥0∞) :
    (∫⁻ ω, f ω ∂P) = ∑ j : E, ∫⁻ ω in {ω | Z ω = j}, f ω ∂P := by sorry
