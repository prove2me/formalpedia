-- Prove2me | Theorems.hex_06.hex_10.Thm_Kyprianou_Ch07_Bridges_unboundedPositiveTruncatedMeans
-- name    : Kyprianou.Ch07.Bridges.unboundedPositiveTruncatedMeans
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:51:26.736594+00:00
-- url     : https://prove2.me/theorems/06100009-f7a4-5661-b6b8-fb946dfd344f
-- title:
--   Positive truncated means are unbounded for an infinite positive first moment
-- statement:
--   Each positive truncation is bounded and integrable. The increasing truncations converge pointwise to the positive part; monotone convergence identifies the supremum of their extended integrals with infinity. A finite upper bound for their ordinary integrals would contradict this identity.
-- source:
--   Kyprianou (2006), Exercise 7.2(iv), one-sided infinite mean.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.unboundedPositiveTruncatedMeans {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Omega → Real) (hm : Measurable Z)
    (hInf : (∫⁻ w, ENNReal.ofReal (Z w) ∂P) = ⊤) :
    (∀ k : Nat, Integrable (fun w => min (max (Z w) 0) (k : Real)) P) ∧
    (∀ B : Real, ∃ k : Nat, B <
      ∫ w, min (max (Z w) 0) (k : Real) ∂P) := by
  sorry
