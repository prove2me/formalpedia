-- Prove2me | Theorems.hex_0f.hex_11.Thm_Kyprianou_Ch09_AppellLane_canonicalMeasurableExponentialClock
-- name    : Kyprianou.Ch09.AppellLane.canonicalMeasurableExponentialClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:32:56.165006+00:00
-- url     : https://prove2.me/theorems/0f11104a-7e2e-58f0-8ce6-f2c67e36610b
-- title:
--   Canonical measurable exponential horizon
-- statement:
--   For each positive rate q, the exponential distribution on the real line and its nonnegative time coordinate give a measurable, finite horizon with exact exponential survival probabilities.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem Kyprianou.Ch09.AppellLane.canonicalMeasurableExponentialClock (q : ℝ) (hq : 0 < q) :
    IsProbabilityMeasure (ProbabilityTheory.expMeasure q) ∧
    Measurable (fun r : ℝ => (r.toNNReal : WithTop ℝ≥0)) ∧
    ∀ t : ℝ≥0, ProbabilityTheory.expMeasure q
      {r : ℝ | (t : WithTop ℝ≥0) < (r.toNNReal : WithTop ℝ≥0)} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))) := by sorry
