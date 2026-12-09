-- Prove2me | solution 1 for DistanceMatrixSNFCore.uniform_odd_cycle_det_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:49:45.466958+00:00
-- url     : https://prove2.me/submissions/22e35da4-5b45-4bd6-bd2d-18817fb1e1d4

theorem solution (b r : Nat) (hb : b ≥ 2) :
    (2 * r + 1) ^ (b - 2) * (b * (r * (r + 1)) * (2 * r + 1)) =
      b * (r * (r + 1)) * (2 * r + 1) ^ (b - 1) := by
  have hpow : (2 * r + 1) ^ (b - 1) = (2 * r + 1) ^ (b - 2) * (2 * r + 1) := by
    have heq : b - 1 = (b - 2) + 1 := by omega
    rw [heq, Nat.pow_succ]
  rw [hpow]
  calc
    (2 * r + 1) ^ (b - 2) * (b * (r * (r + 1)) * (2 * r + 1))
      = (2 * r + 1) ^ (b - 2) * ((2 * r + 1) * (b * (r * (r + 1)))) := by
          rw [Nat.mul_comm (b * (r * (r + 1))) (2 * r + 1)]
    _ = ((2 * r + 1) ^ (b - 2) * (2 * r + 1)) * (b * (r * (r + 1))) := by rw [Nat.mul_assoc]
    _ = b * (r * (r + 1)) * ((2 * r + 1) ^ (b - 2) * (2 * r + 1)) := by rw [Nat.mul_comm]
