-- Prove2me | solution 1 for YM178Core.add_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:33:35.991831+00:00
-- url     : https://prove2.me/submissions/80ecb05c-cfc0-47b6-a17f-fdd6a79a521b

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
