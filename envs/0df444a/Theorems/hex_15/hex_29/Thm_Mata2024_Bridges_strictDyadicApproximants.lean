-- Prove2me | Theorems.hex_15.hex_29.Thm_Mata2024_Bridges_strictDyadicApproximants
-- name    : Mata2024.Bridges.strictDyadicApproximants
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:43:22.190939+00:00
-- url     : https://prove2.me/theorems/15291e99-e945-5162-9309-f7c1526ca71a
-- title:
--   Strict upper dyadic approximants
-- statement:
--   Measurable dyadic ceiling indices produce strictly later times converging to each original nonnegative time.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.strictDyadicApproximants :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    (∀ n, Measurable (C n)) ∧ ∀ t : ℝ≥0,
      (∀ n, t < d n (C n t)) ∧ Tendsto (fun n => d n (C n t)) atTop (𝓝 t) := by sorry
