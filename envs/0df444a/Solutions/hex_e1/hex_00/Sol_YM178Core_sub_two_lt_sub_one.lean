-- Prove2me | solution 1 for YM178Core.sub_two_lt_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:34:38.318654+00:00
-- url     : https://prove2.me/submissions/be8400e1-32a2-401c-bd06-0816d6a6add5

theorem solution (n : Nat) (h : 2 ≤ n) : n - 2 < n - 1 := by
  cases n with
  | zero => cases h
  | succ m =>
    cases m with
    | zero => cases Nat.le_of_succ_le_succ h
    | succ r => exact Nat.lt_succ_self r
