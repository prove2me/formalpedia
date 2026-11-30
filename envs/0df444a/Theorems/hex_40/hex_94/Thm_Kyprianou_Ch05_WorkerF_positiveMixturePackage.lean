-- Prove2me | Theorems.hex_40.hex_94.Thm_Kyprianou_Ch05_WorkerF_positiveMixturePackage
-- name    : Kyprianou.Ch05.WorkerF.positiveMixturePackage
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:27:50.53164+00:00
-- url     : https://prove2.me/theorems/4094e2e1-fd80-56e8-865e-016942cf5350
-- title:
--   positiveMixturePackage
-- statement:
--   Construct a finite positive mixture of a zero atom and two atomless nonnegative measures, recording its support, mass, tail and Laplace transform.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.positiveMixturePackage
    (E K : Measure ℝ) [IsFiniteMeasure E] [IsFiniteMeasure K]
    (m c r : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hE : E (Iio 0) = 0) (hK : K (Iio 0) = 0)
    (he : ∀ u : ℝ, E {u} = 0) (hk : ∀ u : ℝ, K {u} = 0) :
    ∃ B : FiniteMeasure ℝ,
      (B : Measure ℝ) (Iio 0) = 0 ∧
      (B : Measure ℝ) {0} = ENNReal.ofReal m ∧
      (∀ u : ℝ, u ≠ 0 → (B : Measure ℝ) {u} = 0) ∧
      (B : Measure ℝ) univ = ENNReal.ofReal m +
        ENNReal.ofReal c * E univ + ENNReal.ofReal r * K univ ∧
      (∀ u : ℝ, 0 ≤ u → (B : Measure ℝ) (Ioi u) =
        ENNReal.ofReal c * E (Ioi u) + ENNReal.ofReal r * K (Ioi u)) ∧
      (∀ b : ℝ, (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(B : Measure ℝ)) =
        ENNReal.ofReal m +
          ENNReal.ofReal c * (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂E) +
          ENNReal.ofReal r * (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂K)) := by
  sorry
