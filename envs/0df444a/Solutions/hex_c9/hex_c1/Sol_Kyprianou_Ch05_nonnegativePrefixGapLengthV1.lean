-- Prove2me | solution 1 for Kyprianou.Ch05.nonnegativePrefixGapLengthV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:57:43.739858+00:00
-- url     : https://prove2.me/submissions/7f8ed76e-e2cb-40de-bc24-49725cae99cd

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Length of a strict-to-closed prefix jump gap. -/
theorem solution
    {ι : Type} [LinearOrder ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (i : ι) :
    (∑' j, (Iic i).indicator w j) -
      (∑' j, (Iio i).indicator w j) = w i := by
  classical
  have hsum (S : Set ι) : Summable (S.indicator w) :=
    hs.of_nonneg_of_le
      (fun j => by by_cases hj : j ∈ S <;> simp [hj, hw j])
      (fun j => by by_cases hj : j ∈ S <;> simp [hj, hw j])
  rw [← (hsum (Iic i)).tsum_sub (hsum (Iio i))]
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    by_cases hlt : j < i
    · simp [hlt, hlt.le]
    · have hn : ¬ j ≤ i := fun h => hj ((lt_or_eq_of_le h).resolve_left hlt)
      simp [hlt, hn]

