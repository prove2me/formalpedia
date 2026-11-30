-- Prove2me | Theorems.hex_02.hex_03.Thm_Kyprianou_Ch05_passageWeightedTailLaplaceV1
-- name    : Kyprianou.Ch05.passageWeightedTailLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T22:52:03.804125+00:00
-- url     : https://prove2.me/theorems/020362d2-c741-4dab-83a7-91bdc048fb89
-- title:
--   Laplace integral of an exponentially weighted strict tail
-- statement:
--   Tilt the measure by the integrable exponential weight to obtain a finite measure. Fubini on the product with the positive half-line exchanges the tail and spatial integrals. The elementary exponential primitive evaluates the inner interval integral, and removing the tilt yields the difference of Laplace transforms.
-- source:
--   Kyprianou (2006), Exercise 5.5(iii), supporting identity

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.passageWeightedTailLaplaceV1
    (mu : Measure ℝ) (beta q : ℝ) (hb : 0 ≤ beta) (hbq : beta < q)
    (hs : mu (Iio 0) = 0)
    (hi : Integrable (fun z : ℝ => Real.exp (-beta*z)) mu)
    (hq : Integrable (fun z : ℝ => Real.exp (-q*z)) mu) :
    (∫ x in Ioi (0 : ℝ), Real.exp ((beta-q)*x) *
      (∫ z in Ioi x, Real.exp (-beta*z) ∂mu) ∂volume) =
      ((∫ z, Real.exp (-beta*z) ∂mu) -
        (∫ z, Real.exp (-q*z) ∂mu)) / (q-beta) := by sorry
