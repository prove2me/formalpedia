-- Prove2me | Theorems.hex_15.hex_a7.Thm_LoeffenRenaud2010_Bridges_discounted_time_linear_mass
-- name    : LoeffenRenaud2010.Bridges.discounted_time_linear_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:53:41.814712+00:00
-- url     : https://prove2.me/theorems/15a716c7-e401-51d7-b988-b1ebe0d69119
-- title:
--   A measure with linear time-window mass has finite discounted mass
-- statement:
--   Dominate the discounted pointwise density by a geometric sum of finite time windows, and use that the window masses grow at most linearly.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.discounted_time_linear_mass (μ : Measure ℝ≥0) (m : ℝ≥0∞) (hm : m < ⊤)
    (hμ : ∀ n : ℕ, μ (Iic ((n+1 : ℕ) : ℝ≥0)) ≤ ((n+1 : ℕ) : ℝ≥0∞) * m)
    (a : ℝ) (ha : 0 < a) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (-a * (t : ℝ))) ∂μ) < ⊤ := by
  sorry
