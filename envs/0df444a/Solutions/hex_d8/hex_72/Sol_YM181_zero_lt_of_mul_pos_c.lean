-- Prove2me | solution 1 for YM181.zero_lt_of_mul_pos_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:16:51.500386+00:00
-- url     : https://prove2.me/submissions/10b402fe-ab4c-455e-aa50-7a962972fad5

theorem solution {a b : Nat} (h : 0 < a * b) : 0 < b := by
  cases b with
  | zero =>
    rw [Nat.mul_zero] at h
    cases h
  | succ k =>
    exact Nat.zero_lt_succ k
