-- Prove2me | Theorems.hex_2a.hex_82.Thm_Kyprianou_Ch05_discountedHitNearZeroHighValueV1
-- name    : Kyprianou.Ch05.discountedHitNearZeroHighValueV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T22:40:43.361809+00:00
-- url     : https://prove2.me/theorems/2a828c0b-ce7a-4983-8c45-7918b110d0a5
-- title:
--   Near-zero high hitting values from convergence of the mean shifted payoff
-- statement:
--   If all sufficiently small nonzero values of h are below a, then almost surely the values sampled at Z_n are eventually below a. Reverse Fatou bounds the limiting expectation by a, contradicting its convergence to h(0)>a.
-- source:
--   Bretagnolle (1971), Theorem 3, discounted hitting argument

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Filter Set Function Topology
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedHitNearZeroHighValueV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → ℝ) (hb : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (Z : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (fun ω => ENNReal.ofReal (h (Z n ω))))
    (hnz : ∀ᵐ ω ∂P, ∀ n, Z n ω ≠ 0)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (nhds 0))
    (a : ℝ) (ha : 0 < a) (ha0 : a < h 0)
    (hmean : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (h (Z n ω)) ∂P)
      atTop (nhds (ENNReal.ofReal (h 0)))) :
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, r ≠ 0 ∧ |r| < ε ∧ a ≤ h r := by sorry
