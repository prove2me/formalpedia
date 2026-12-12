-- Prove2me | solution 2 for TapeMulV2.ceilTwoSqrt_spec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:48:29.909014+00:00
-- url     : https://prove2.me/submissions/1ee5ff45-e3a7-4d93-acbc-eba400ac49e8

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_a5.hex_bf.Thm_TapeMulV2_newtonIsqrt_correct

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (m : Nat) (hm : 1 ≤ m) :
    (ceilTwoSqrt m - 1) * (ceilTwoSqrt m - 1) < 4 * m ∧
    4 * m ≤ ceilTwoSqrt m * ceilTwoSqrt m := by
  unfold ceilTwoSqrt
  have hcorr := newtonIsqrt_correct (4 * m)
  generalize hr_eq : newtonIsqrt (4 * m) = r at hcorr ⊢
  have hr_pos : 1 ≤ r := by
    match r with
    | 0 => simp at hcorr; omega
    | _ + 1 => omega
  by_cases heq : r * r = 4 * m
  · simp only [heq, ite_true]
    have hlt : (r - 1) * (r - 1) < r * r := by
      match r with
      | 0 => omega
      | k + 1 =>
          simp only [Nat.add_sub_cancel]
          rw [Nat.add_mul, Nat.mul_add]
          omega
    omega
  · simp only [heq, ite_false]
    have hlt : r * r < 4 * m := by omega
    exact ⟨by simpa using hlt, Nat.le_of_lt hcorr.2⟩
