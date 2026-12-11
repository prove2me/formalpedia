-- Prove2me | solution 2 for QuantumBiologicalClocks.T26_fano_min_strictly_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:18:44.484986+00:00
-- url     : https://prove2.me/submissions/8bf1c5fa-e14a-4eac-9949-39c26c36bf4c

theorem solution (p q a : Int) (hp : 0 < p) (hpq : p ≤ q) (ha : 0 ≤ a) :
    0 < 4 * (1 + a) * (q * q) - (3 + a) * (p * p) := by
  have hpp : p * p ≤ q * q := Int.mul_le_mul hpq hpq (by omega) (by omega)
  have h1 : (3 + a) * (p * p) ≤ (3 + a) * (q * q) := Int.mul_le_mul_of_nonneg_left hpp (by omega)
  have hq2 : 0 < q * q := Int.mul_pos (by omega) (by omega)
  have hd : 4 * (1 + a) * (q * q) - (3 + a) * (q * q) = (1 + 3 * a) * (q * q) := by
    rw [← Int.sub_mul]
    have : 4 * (1 + a) - (3 + a) = 1 + 3 * a := by omega
    rw [this]
  have hpos : 0 < (1 + 3 * a) * (q * q) := Int.mul_pos (by omega) hq2
  omega
