-- Prove2me | Theorems.hex_28.hex_c0.Thm_allPositiveTimeCompensationOfBoundedHorizonsV1
-- name    : allPositiveTimeCompensationOfBoundedHorizonsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:58:45.098709+00:00
-- url     : https://prove2.me/theorems/28c00cc3-8f6b-57cd-a886-80c1f02b6457
-- title:
--   Extend positive-time compensation from bounded horizons
-- statement:
--   If two expected nonnegative marked integrals agree in every bounded natural-time window, they agree on all positive time, provided the bounded-window integrals are measurable.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

theorem allPositiveTimeCompensationOfBoundedHorizonsV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (M : Ω → Measure (ℝ × E)) (Q : Measure (ℝ × E))
    (f : Ω → ℝ × E → ENNReal) (hf : ∀ w, Measurable (f w))
    (hM : ∀ n : ℕ, Measurable (fun w => ∫⁻ z in Ioc (0 : ℝ) (n : ℝ) ×ˢ univ, f w z ∂M w))
    (hQ : ∀ n : ℕ, Measurable (fun w => ∫⁻ z in Ioc (0 : ℝ) (n : ℝ) ×ˢ univ, f w z ∂Q))
    (hEq : ∀ n : ℕ, (∫⁻ w, ∫⁻ z in Ioc (0 : ℝ) (n : ℝ) ×ˢ univ, f w z ∂M w ∂P) =
        ∫⁻ w, ∫⁻ z in Ioc (0 : ℝ) (n : ℝ) ×ˢ univ, f w z ∂Q ∂P) :
    (∫⁻ w, ∫⁻ z in Ioi (0 : ℝ) ×ˢ univ, f w z ∂M w ∂P) =
      ∫⁻ w, ∫⁻ z in Ioi (0 : ℝ) ×ˢ univ, f w z ∂Q ∂P := by sorry
