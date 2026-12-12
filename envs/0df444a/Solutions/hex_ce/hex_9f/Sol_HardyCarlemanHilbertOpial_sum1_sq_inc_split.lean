-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sum1_sq_inc_split
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:57:33.335027+00:00
-- url     : https://prove2.me/submissions/0d3eebbd-5ce5-4ff6-bf0d-f68e5ed606a6

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial
theorem solution (y : Nat → Int) :
    ∀ M : Nat,
      sum1 (fun k => (y k - y (k - 1)) ^ 2) M
        = sum1 (fun k => posInc y k ^ 2) M + sum1 (fun k => negInc y k ^ 2) M := by
  intro M
  induction M with
  | zero => simp [sum1]
  | succ k ih =>
    simp only [sum1]
    rw [ih]
    have e : k + 1 - 1 = k := by omega
    have key : (y (k+1) - y k) ^ 2 = posInc y (k+1) ^ 2 + negInc y (k+1) ^ 2 := by
      unfold posInc negInc
      simp only [e]
      by_cases h : y k ≤ y (k+1)
      · have : ¬ y (k+1) < y k := by omega
        simp [h, this]
      · have : y (k+1) < y k := by omega
        simp only [h, this, if_true, if_false]
        have : y k - y (k+1) = -(y (k+1) - y k) := by omega
        rw [this]
        simp [Int.pow_succ, Int.neg_mul_neg]
    simp only [e]
    omega
