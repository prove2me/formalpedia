-- Prove2me | solution 1 for YM180.real_part_suN_projection_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:41:37.360882+00:00
-- url     : https://prove2.me/submissions/a8708fbb-8127-4531-a23f-4a60a5eea6c8

import Theorems.hex_30.hex_96.Thm_YM180_add_le_add_left_c
import Theorems.hex_15.hex_75.Thm_YM180_add_mul_c
import Theorems.hex_66.hex_30.Thm_YM180_mul_le_mul_left_c

open YM180

theorem solution (N rn rd : Nat) (hN : 2 ≤ N) (hr : rn ≤ rd) :
    N * rd + (N - 2) * rn ≤ 2 * (N - 1) * rd := by
  have h1 : (N - 2) * rn ≤ (N - 2) * rd := mul_le_mul_left_c (N - 2) hr
  have h2 : N * rd + (N - 2) * rn ≤ N * rd + (N - 2) * rd := add_le_add_left_c h1 (N * rd)
  have h3 : N * rd + (N - 2) * rd = (N + (N - 2)) * rd := (add_mul_c N (N - 2) rd).symm
  have h4 : N + (N - 2) = 2 * (N - 1) := by
    cases N with
    | zero => cases hN
    | succ k =>
      cases k with
      | zero => cases Nat.le_of_succ_le_succ hN
      | succ m =>
        -- N = m + 2: (m + 2) + m = 2 * (m + 1)
        change (m + 1 + 1) + m = 2 * (m + 1)
        rw [Nat.two_mul, Nat.add_assoc (m + 1) 1 m, Nat.add_comm 1 m]
  rw [h4] at h3
  exact Eq.subst (motive := fun x => N * rd + (N - 2) * rn ≤ x) h3 h2
