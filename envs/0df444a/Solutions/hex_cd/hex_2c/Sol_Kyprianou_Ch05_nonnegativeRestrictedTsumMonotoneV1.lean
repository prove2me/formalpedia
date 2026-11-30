-- Prove2me | solution 1 for Kyprianou.Ch05.nonnegativeRestrictedTsumMonotoneV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:57:44.009695+00:00
-- url     : https://prove2.me/submissions/f5125c02-09dc-477e-b825-1d9a82b19a4d

import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Probability.ConditionalProbability
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Restricted sum monotonicity for a summable nonnegative family. -/
theorem solution
    {ι : Type} (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (A B : Set ι) (hAB : A ⊆ B) :
    (∑' i, A.indicator w i) ≤ ∑' i, B.indicator w i := by
  classical
  have hsum (S : Set ι) : Summable (S.indicator w) :=
    hs.of_nonneg_of_le
      (fun i => by by_cases hi : i ∈ S <;> simp [hi, hw i])
      (fun i => by by_cases hi : i ∈ S <;> simp [hi, hw i])
  apply Summable.tsum_le_tsum _ (hsum A) (hsum B)
  intro i
  by_cases hi : i ∈ A
  · simp [hi, hAB hi]
  · by_cases hb : i ∈ B <;> simp [hi, hb, hw i]

