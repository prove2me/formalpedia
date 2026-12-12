-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.sum1_sq_inc_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:44:01.694465+00:00
-- url     : https://prove2.me/submissions/9f2ecbb3-cbce-4928-8323-abe9f46ab926

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (y : Nat → Int) :
    ∀ M : Nat,
      sum1 (fun k => (y k - y (k - 1)) ^ 2) M
        = sum1 (fun k => posInc y k ^ 2) M + sum1 (fun k => negInc y k ^ 2) M
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := solution y m
    rw [sum1, sum1, sum1]
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    have hstep : (y (m + 1) - y m) ^ 2 = posInc y (m + 1) ^ 2 + negInc y (m + 1) ^ 2 := by
      unfold posInc negInc; rw [hsub]
      by_cases h : y m ≤ y (m + 1)
      · have hnot : ¬ (y (m + 1) < y m) := by omega
        simp only [h, hnot, ↓reduceIte]; grind
      · have hlt : y (m + 1) < y m := by omega
        simp only [h, hlt, ↓reduceIte]; grind
    omega
