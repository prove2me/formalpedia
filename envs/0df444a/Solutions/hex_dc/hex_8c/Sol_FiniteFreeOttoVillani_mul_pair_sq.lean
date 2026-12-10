-- Prove2me | solution 1 for FiniteFreeOttoVillani.mul_pair_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:57:25.270552+00:00
-- url     : https://prove2.me/submissions/7ee02104-89aa-414c-89b9-eb1f95e0d7ee

theorem solution (p q : Int) : (p * q) * (p * q) = (p * p) * (q * q) := by
  rw [Int.mul_assoc p q (p * q), ← Int.mul_assoc q p q, Int.mul_comm q p,
      Int.mul_assoc p q q, ← Int.mul_assoc p p (q * q)]
