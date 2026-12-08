-- Prove2me | solution 1 for LineGraphCore.wheel_line_even_non3_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:49:48.54275+00:00
-- url     : https://prove2.me/submissions/888121c6-48ee-4268-8fd3-32c1c55775f9

theorem solution (n : Nat) (hn : 4 ≤ n) :
    n + (n - 1) + 1 = 2 * n := by
  omega
