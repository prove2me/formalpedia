-- Prove2me | Theorems.hex_2a.hex_2e.Thm_iidExponentialClockOvershootWithPathTestsV8
-- name    : iidExponentialClockOvershootWithPathTestsV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:17:54.246538+00:00
-- url     : https://prove2.me/theorems/2a2e2823-4077-5fd1-b196-117f3c62ed6f
-- title:
--   Exponential clock crossing law with full path and unused-mark tests
-- statement:
--   For independent exponential clock marks independent of the process path, the overshoot at the first crossing of a level has the original exponential law, even after restricting by an arbitrary measurable path-and-other-marks test at the crossing index.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked clock regeneration

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open MeasureTheory ProbabilityTheory MeasurableSpace Set
set_option autoImplicit false
open scoped NNReal ENNReal

theorem iidExponentialClockOvershootWithPathTestsV8
    {Ω I E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Nat → Ω → NNReal) (X : I → Ω → E)
    (hM : ∀ j, Measurable (M j)) (hX : ∀ t, Measurable (X t))
    (hIID : iIndepFun M P)
    (hPath : IndepFun (fun w j => M j w) (fun w t => X t w) P)
    (ν : Measure NNReal) (hν : ∀ n, Measure.map (M n) P = ν)
    (rate : ℝ) (hExp : ∀ n (u : NNReal),
      P {w | u < M n w} = ENNReal.ofReal (Real.exp (-rate*(u:ℝ))))
    (S : Nat → Set ((Nat → NNReal) × (I → E))) (hS : ∀ n, MeasurableSet (S n))
    (s : NNReal) (residual : Ω → NNReal) (hRes : Measurable residual)
    (hR : ∀ n w, ((fun j => if j = n then (0 : NNReal) else M j w), (fun t => X t w)) ∈ S n →
      (∑ j ∈ Finset.range n, M j w) ≤ s → s < (∑ j ∈ Finset.range (n+1), M j w) →
      residual w = (∑ j ∈ Finset.range (n+1), M j w) - s) :
    let D (n : Nat) : Set Ω :=
      {w | ((fun j => if j = n then (0 : NNReal) else M j w), (fun t => X t w)) ∈ S n ∧
        (∑ j ∈ Finset.range n, M j w) ≤ s ∧ s < (∑ j ∈ Finset.range (n+1), M j w)}
    Measure.map residual (P.restrict (⋃ n, D n)) = (P (⋃ n, D n)) • ν := by sorry
