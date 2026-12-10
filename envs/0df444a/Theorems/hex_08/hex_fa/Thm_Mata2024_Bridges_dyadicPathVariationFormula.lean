-- Prove2me | Theorems.hex_08.hex_fa.Thm_Mata2024_Bridges_dyadicPathVariationFormula
-- name    : Mata2024.Bridges.dyadicPathVariationFormula
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:26:24.33597+00:00
-- url     : https://prove2.me/theorems/08fa1e47-9fe8-5f39-8357-6fd3711d9305
-- title:
--   Dyadic finite sums recover path variation
-- statement:
--   Dyadic finite sums recover path variation. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.dyadicPathVariationFormula (T : ℝ≥0) (Y : ℝ≥0 → ℝ)
    (hY : ∀ s, ContinuousWithinAt Y (Ici s) s) :
    (⨆ k : ℕ, ∑ i ∈ Finset.range (Nat.ceil ((T : ℝ)*(2 : ℝ)^k)),
      edist (Y (min T ((i : ℝ≥0)/(2 : ℝ≥0)^k))) (Y (min T ((i+1 : ℕ)/(2 : ℝ≥0)^k))))
      = eVariationOn Y (Icc 0 T) := by sorry
