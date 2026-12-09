-- Prove2me | Theorems.hex_35.hex_65.Thm_Noba2021_Bridges_discountedCycleGeometricBound
-- name    : Noba2021.Bridges.discountedCycleGeometricBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:51:01.116259+00:00
-- url     : https://prove2.me/theorems/356513fb-7cfa-5da8-85ed-c56a6bd9e72c
-- title:
--   Geometric bound on discounted reflection cycles
-- statement:
--   Cash per cycle bounded by its discounted clock gives finite total expected discounted cash if the clock contracts geometrically.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.discountedCycleGeometricBound (r C : ℝ≥0∞) (hr : r < 1) (hC : C < ⊤)
    (clock cash : ℕ → ℝ≥0∞) (h0 : clock 0 ≤ 1)
    (hstep : ∀ n, clock (n+1) ≤ r * clock n)
    (hcash : ∀ n, cash n ≤ C * clock n) :
    (∀ n, clock n ≤ r^n) ∧ (∑' n, cash n) < ⊤ := by sorry
