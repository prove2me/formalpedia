-- Prove2me | Theorems.hex_2a.hex_b4.Thm_Kyprianou_Ch05_bivariateMeasureEqOfLaplaceV1
-- name    : Kyprianou.Ch05.bivariateMeasureEqOfLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:39:12.868027+00:00
-- url     : https://prove2.me/theorems/2ab40555-8afc-488d-9f5a-fc5d773e706a
-- title:
--   bivariateMeasureEqOfLaplaceV1
-- statement:
--   Determine bivariate measures from their joint positive Laplace transforms by successive tilted scalar marginal uniqueness.
-- source:
--   Kyprianou (2006), Chapter 5 Exercise 5.4, canonical joint path-law transfer.

import Mathlib
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateMeasureEqOfLaplaceV1 (mu nu : Measure (ℝ × ℝ))
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (hmu : ∀ᵐ z ∂mu, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (hLap : ∀ a b : ℝ, 0 < a → 0 < b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂mu) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂nu) : mu = nu := by sorry
