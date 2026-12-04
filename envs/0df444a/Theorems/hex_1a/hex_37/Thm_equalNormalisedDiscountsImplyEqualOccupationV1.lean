-- Prove2me | Theorems.hex_1a.hex_37.Thm_equalNormalisedDiscountsImplyEqualOccupationV1
-- name    : equalNormalisedDiscountsImplyEqualOccupationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:55:35.973533+00:00
-- url     : https://prove2.me/theorems/1a37bb4a-d16b-5229-9755-70e4b3e7895a
-- title:
--   Remove matching exponential discounts from occupation integrals
-- statement:
--   If two nonnegative occupation integrals have the same strictly positive exponential discounts, including a common finite scale, then their undiscounted integrals agree, even when they are infinite.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, normalized occupation bridge

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Theorems.hex_5b.hex_e3.Thm_removePositiveExponentialDiscountByMonotoneLIntegralV1
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem equalNormalisedDiscountsImplyEqualOccupationV1
    {E D : Type} [MeasurableSpace E] [MeasurableSpace D]
    (M : Measure E) (N : Measure D)
    (f : E → ENNReal) (g : D → ENNReal)
    (hf : Measurable f) (hg : Measurable g)
    (T : E → ℝ) (S : D → ℝ)
    (hT : Measurable T) (hS : Measurable S)
    (hT₀ : ∀ x, 0 ≤ T x) (hS₀ : ∀ y, 0 ≤ S y)
    (hEq : ∀ q : ℝ, 0 < q →
      ENNReal.ofReal q * (∫⁻ x, ENNReal.ofReal (Real.exp (-q * T x)) * f x ∂M) =
        ENNReal.ofReal q * (∫⁻ y, ENNReal.ofReal (Real.exp (-q * S y)) * g y ∂N)) :
    (∫⁻ x, f x ∂M) = ∫⁻ y, g y ∂N := by sorry
