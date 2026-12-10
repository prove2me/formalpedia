-- Prove2me | solution 1 for Airr_8Y0B2W.add_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:24:25.629642+00:00
-- url     : https://prove2.me/submissions/cfaa41b7-cfa3-4e55-92f4-1c72d4b368d8

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
