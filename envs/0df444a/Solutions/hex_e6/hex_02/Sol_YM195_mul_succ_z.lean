-- Prove2me | solution 1 for YM195.mul_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:26:20.509258+00:00
-- url     : https://prove2.me/submissions/2dd1ad8d-546c-49bf-9d96-1b5108f3c1a7

theorem solution (a b : Nat) : a * Nat.succ b = a * b + a := rfl
