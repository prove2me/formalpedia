-- Prove2me | Theorems.hex_33.hex_c1.Thm_exponentialMarkedFirstCrossingLawV8
-- name    : exponentialMarkedFirstCrossingLawV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:11:56.792164+00:00
-- url     : https://prove2.me/theorems/33c12866-999a-5dbb-9f39-2164ff68b477
-- title:
--   Exponential overshoot at the first cumulative-mark crossing
-- statement:
--   At the first crossing of a fixed level by cumulative independent exponential marks, the residual mark has the original exponential law. The formula permits an arbitrary measurable event determined by the past for each possible crossing index.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked clock regeneration

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem exponentialMarkedFirstCrossingLawV8
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (past : Nat → Ω → A) (mark : Nat → Ω → NNReal)
    (hPast : ∀ n, Measurable (past n)) (hMark : ∀ n, Measurable (mark n))
    (hInd : ∀ n, Measure.map (fun w => (past n w,mark n w)) P =
      (Measure.map (past n) P).prod (Measure.map (mark n) P))
    (ν : Measure NNReal) (hν : ∀ n, Measure.map (mark n) P = ν)
    (rate : ℝ) (hExp : ∀ n (u : NNReal),
      P {w | u < mark n w} = ENNReal.ofReal (Real.exp (-rate*(u:ℝ))))
    (score : Nat → A → NNReal) (hScore : ∀ n, Measurable (score n))
    (hStep : ∀ n w, score (n+1) (past (n+1) w) = score n (past n w) + mark n w)
    (S : Nat → Set A) (hS : ∀ n, MeasurableSet (S n)) (s : NNReal)
    (residual : Ω → NNReal) (hRes : Measurable residual)
    (hR : ∀ n w, past n w ∈ S n → score n (past n w) ≤ s → s < score (n+1) (past (n+1) w) →
      residual w = score (n+1) (past (n+1) w) - s) :
    let D (n : Nat) : Set Ω :=
      {w | past n w ∈ S n ∧ score n (past n w) ≤ s ∧ s < score (n+1) (past (n+1) w)}
    Measure.map residual (P.restrict (⋃ n, D n)) = (P (⋃ n, D n)) • ν := by sorry
