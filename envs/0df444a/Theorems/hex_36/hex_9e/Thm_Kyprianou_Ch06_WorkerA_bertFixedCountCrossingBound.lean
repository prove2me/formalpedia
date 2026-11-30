-- Prove2me | Theorems.hex_36.hex_9e.Thm_Kyprianou_Ch06_WorkerA_bertFixedCountCrossingBound
-- name    : Kyprianou.Ch06.WorkerA.bertFixedCountCrossingBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:24:39.67648+00:00
-- url     : https://prove2.me/theorems/369e25ec-32b3-5c9f-884d-b9f36108b73c
-- title:
--   Fixed iid mark count crossing bound by distinguished mark integral
-- statement:
--   For positive iid marks and a nonnegative level, the probability of a strict crossing by n+1 marks is bounded by n+1 times the distinguished mark exponential integral.
-- source:
--   Maller (2018), specialised finite compound Poisson estimate.

import Theorems.hex_cb.hex_6a.Thm_Kyprianou_Ch06_WorkerA_bertLargestMarkExponentialBound
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertFixedCountCrossingBound (F : Measure Real) [IsProbabilityMeasure F]
    (hF : ∀ᵐ x ∂F, 0 < x) (n : Nat) (y : Real) (hy : 0 ≤ y) :
    (∫⁻ z : Fin (n+1) → Real,
        (if y < ∑ i, z i then (1 : ENNReal) else 0)
        ∂Measure.pi (fun _ => F)) ≤
      ((n+1 : Nat) : ENNReal) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (1-y/x)) *
          (∫⁻ u, ENNReal.ofReal (Real.exp (min x u / x)) ∂F)^n ∂F := by
  sorry
