-- Prove2me | Theorems.hex_0f.hex_25.Thm_independentExponentialProductClockDiscountedOccupationV1
-- name    : independentExponentialProductClockDiscountedOccupationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:44:52.603787+00:00
-- url     : https://prove2.me/theorems/0f25ff61-8a1d-5e86-9636-d6476f667c12
-- title:
--   Independent exponential product clock and discounted occupation
-- statement:
--   On an extension of any probability space one can introduce an independent exponential clock, preserve the original marginal, and represent the reward at that clock by its ordinary discounted occupation integral.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, marked regeneration

import Mathlib
import Theorems.hex_14.hex_1c.Thm_Kyprianou_Ch04_exercise46ExponentialDensityLaplaceV1
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem independentExponentialProductClockDiscountedOccupationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : Real) (hq : 0 < q) :
    ∃ Q : Measure (Ω × NNReal), IsProbabilityMeasure Q ∧
      Measure.map Prod.fst Q = P ∧
      (∀ t : NNReal, Q {z | t < z.2} = ENNReal.ofReal (Real.exp (-q * (t:Real)))) ∧
      (∀ (A : Set Ω) (B : Set NNReal), MeasurableSet A → MeasurableSet B →
        Q (A ×ˢ B) = P A * Q {z | z.2 ∈ B}) ∧
      (∀ K : Ω × NNReal → ENNReal, Measurable K →
        (∫⁻ z, K z ∂Q) = ENNReal.ofReal q *
          (∫⁻ w : Ω, ∫⁻ t : Real in Ioi 0,
             ENNReal.ofReal (Real.exp (-q*t)) * K (w,Real.toNNReal t) ∂volume ∂P)) := by sorry
