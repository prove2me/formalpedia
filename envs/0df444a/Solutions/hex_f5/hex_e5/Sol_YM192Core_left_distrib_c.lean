-- Prove2me | solution 1 for YM192Core.left_distrib_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:40:06.608969+00:00
-- url     : https://prove2.me/submissions/106ecbd9-3598-4186-9070-4cda04c00e48

theorem solution (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c := by
  intro c; exact Nat.left_distrib a b c
