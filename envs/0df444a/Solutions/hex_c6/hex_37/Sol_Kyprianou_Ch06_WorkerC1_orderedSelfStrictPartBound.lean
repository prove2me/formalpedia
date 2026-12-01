-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.orderedSelfStrictPartBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T22:45:47.993153+00:00
-- url     : https://prove2.me/submissions/103b3852-8ec6-4055-9265-88aa71d109bc

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {I L : Type} [Countable I] [LinearOrder L]
    (x : I → L) (a : I → Real)
    (ha : ∀ i, 0 ≤ a i) (hsa : Summable a) :
    (∑' j, a j * ∑' i, if x j < x i then a i else 0) ≤
      ∑' i, a i * ∑' j, if x i ≤ x j then a j else 0 := by
  classical
  have hsStrict (i : I) :
      Summable (fun j => if x i < x j then a j else 0) :=
    Summable.of_nonneg_of_le
      (fun j => by split <;> simp [ha])
      (fun j => by split <;> simp [ha]) hsa
  have hsWeak (i : I) :
      Summable (fun j => if x i ≤ x j then a j else 0) :=
    Summable.of_nonneg_of_le
      (fun j => by split <;> simp [ha])
      (fun j => by split <;> simp [ha]) hsa
  have hStrictBound (i : I) :
      (∑' j, if x i < x j then a j else 0) ≤ ∑' j, a j :=
    (hsStrict i).tsum_le_tsum
      (fun j => by split <;> simp [ha]) hsa
  have hWeakBound (i : I) :
      (∑' j, if x i ≤ x j then a j else 0) ≤ ∑' j, a j :=
    (hsWeak i).tsum_le_tsum
      (fun j => by split <;> simp [ha]) hsa
  have hsOuterStrict : Summable
      (fun i => a i * ∑' j, if x i < x j then a j else 0) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (ha i) (tsum_nonneg fun j => by split <;> simp [ha]))
      (fun i => mul_le_mul_of_nonneg_left (hStrictBound i) (ha i))
      (hsa.mul_right (∑' j, a j))
  have hsOuterWeak : Summable
      (fun i => a i * ∑' j, if x i ≤ x j then a j else 0) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (ha i) (tsum_nonneg fun j => by split <;> simp [ha]))
      (fun i => mul_le_mul_of_nonneg_left (hWeakBound i) (ha i))
      (hsa.mul_right (∑' j, a j))
  change (∑' i, a i * ∑' j, if x i < x j then a j else 0) ≤
    ∑' i, a i * ∑' j, if x i ≤ x j then a j else 0
  apply hsOuterStrict.tsum_le_tsum
  · intro i
    exact mul_le_mul_of_nonneg_left
      ((hsStrict i).tsum_le_tsum
        (fun j => by
          by_cases h : x i < x j
          · simp [h, le_of_lt h]
          · by_cases hw : x i ≤ x j
            · simp [h, hw, ha]
            · simp [h, hw]) (hsWeak i))
      (ha i)
  · exact hsOuterWeak
