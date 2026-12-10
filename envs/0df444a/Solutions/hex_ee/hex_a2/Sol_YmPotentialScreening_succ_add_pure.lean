-- Prove2me | solution 1 for YmPotentialScreening.succ_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:27:29.928326+00:00
-- url     : https://prove2.me/submissions/27abeb40-84aa-44a1-bdc4-a15218a5f9f3

theorem solution (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := Nat.succ_add a b
