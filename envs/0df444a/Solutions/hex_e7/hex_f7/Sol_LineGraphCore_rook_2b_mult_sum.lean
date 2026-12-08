-- Prove2me | solution 1 for LineGraphCore.rook_2b_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:49:11.826189+00:00
-- url     : https://prove2.me/submissions/96ec1b71-e7a5-4856-93ca-ef41aa9d21be

theorem solution (b : Nat) (hb : 2 ≤ b) :
    b + 1 + (b - 1) = 2 * b := by
  omega
