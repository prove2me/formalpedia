-- Prove2me | Theorems.hex_28.hex_49.Thm_commonClockRangeEstimatorYieldsDeterministicProportionalityV1
-- name    : commonClockRangeEstimatorYieldsDeterministicProportionalityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:50:39.210066+00:00
-- url     : https://prove2.me/theorems/28496baa-e6f2-5ec5-8390-858b01bb5087
-- title:
--   Common range estimator limits force deterministic clock proportionality
-- statement:
--   Two clocks of the same support with a common sequence of statewise estimators and deterministic normalizers are related by one deterministic positive scale, provided the limits identify both clocks before their terminal plateaus.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
set_option autoImplicit false

theorem commonClockRangeEstimatorYieldsDeterministicProportionalityV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f g : Ω → StieltjesFunction NNReal)
    (E : ℕ → Ω → NNReal → ℝ) (a b : ℕ → ℝ) (ha : ∀ n, a n ≠ 0) (hb : ∀ n, b n ≠ 0)
    (hGood : ∀ᵐ w ∂P, Continuous (f w) ∧ Continuous (g w) ∧
      f w 0 = 0 ∧ g w 0 = 0 ∧ (f w).measure.support = (g w).measure.support ∧
      (∀ t : NNReal, 0 < t → 0 < f w t ∧ 0 < g w t) ∧
      ∀ t : NNReal, (∃ u, f w t < f w u) →
        Tendsto (fun n => E n w t/a n) atTop (𝓝 (f w t)) ∧
        Tendsto (fun n => E n w t/b n) atTop (𝓝 (g w t))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ w ∂P, ∀ t, g w t = c * f w t := by sorry
