-- Prove2me | solution 1 for QDeformedDiscreteRicci.grassmann_bbt_row_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:09:57.377359+00:00
-- url     : https://prove2.me/submissions/d061d479-c3d3-42d6-90a4-31364205aea3

theorem solution (q K M : Int) :
    let b1 := (K - 1) * (M - 1) * q
    b1 + (M - 1) * q * (q * (K - 1)) + (K - 1) * q * (q * (M - 1)) + b1 * (q * q)
      = b1 * ((q + 1) * (q + 1)) := by
  intro b1
  have c1 : (M - 1) * q * (q * (K - 1)) = b1 * q := by
    dsimp [b1]
    calc
      (M - 1) * q * (q * (K - 1))
        = (M - 1) * q * ((K - 1) * q) := by rw [Int.mul_comm q (K - 1)]
      _ = ((M - 1) * q) * (K - 1) * q := (Int.mul_assoc _ _ _).symm
      _ = ((K - 1) * ((M - 1) * q)) * q := by rw [Int.mul_comm ((M - 1) * q) (K - 1)]
      _ = (K - 1) * (M - 1) * q * q := by rw [← Int.mul_assoc (K - 1) (M - 1) q]
  have c2 : (K - 1) * q * (q * (M - 1)) = b1 * q := by
    dsimp [b1]
    calc
      (K - 1) * q * (q * (M - 1))
        = (K - 1) * q * ((M - 1) * q) := by rw [Int.mul_comm q (M - 1)]
      _ = ((K - 1) * q) * (M - 1) * q := (Int.mul_assoc _ _ _).symm
      _ = (K - 1) * (q * (M - 1)) * q := by rw [Int.mul_assoc (K - 1) q (M - 1)]
      _ = (K - 1) * ((M - 1) * q) * q := by rw [Int.mul_comm q (M - 1)]
      _ = (K - 1) * (M - 1) * q * q := by rw [← Int.mul_assoc (K - 1) (M - 1) q]
  rw [c1, c2]
  have hR : (q + 1) * (q + 1) = 1 + q + q + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]; omega
  rw [hR, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one]
