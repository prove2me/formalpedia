-- Prove2me | solution 1 for LineGraphCore.wheel_line_odd_non3_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:50:58.744642+00:00
-- url     : https://prove2.me/submissions/940af453-dbed-4b75-bba2-c3f22ed6200b

theorem solution (n : Nat) (hn : 5 ≤ n) :
    (n - 1) + n + 1 = 2 * n := by
  omega
