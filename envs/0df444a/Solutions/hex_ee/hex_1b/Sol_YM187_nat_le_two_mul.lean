-- Prove2me | solution 1 for YM187.nat_le_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:32:04.06036+00:00
-- url     : https://prove2.me/submissions/a5c97a5e-df70-47fb-a4a7-9a38a2005099

theorem solution (a : Nat) : a ≤ 2 * a := by
  have h1 : 1 * a ≤ 2 * a := Nat.mul_le_mul_right a (by decide : 1 ≤ 2)
  exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul a).symm) h1
