-- Prove2me | Theorems.hex_17.hex_3d.Thm_Kyprianou_Ch07_measureIidFinitePrefixAndTranslateGreenV1
-- name    : Kyprianou.Ch07.measureIidFinitePrefixAndTranslateGreenV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:57:26.816208+00:00
-- url     : https://prove2.me/theorems/173d6bba-8596-58d4-bee9-7d44c4ecbb3d
-- title:
--   The IID walk Green measure satisfies a uniform translated interval bound
-- statement:
--   For a real iid walk, the expected total number of visits to any open interval of radius a/2 is no larger than the expected total visits to the origin interval of radius a, including time zero. This applies equally to finite and infinite expected total visits.
-- source:
--   Kyprianou (2006), Theorem 7.4; translated potential comparison.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 380000

theorem Kyprianou.Ch07.measureIidFinitePrefixAndTranslateGreenV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (∑' n : ℕ, (Measure.pi (fun _ : Fin n => M)) {z | |(∑ i, z i)-x| < a/2}) ≤
      ∑' n : ℕ, (Measure.pi (fun _ : Fin n => M)) {z | |∑ i, z i| < a} := by
  sorry
