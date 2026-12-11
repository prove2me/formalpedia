-- Prove2me | solution 1 for HunterOddResolution.power_series_positivity_coeff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:54:19.738263+00:00
-- url     : https://prove2.me/submissions/f884a0d0-fa86-4c68-8c68-ddc68d7acd89

theorem solution (p q r : Nat) (_hp : 1 ≤ p) (hpq : p ≤ q) :
    p ^ (r + 1) ≤ p * q ^ r := by
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left p (Nat.pow_le_pow_left hpq r)
