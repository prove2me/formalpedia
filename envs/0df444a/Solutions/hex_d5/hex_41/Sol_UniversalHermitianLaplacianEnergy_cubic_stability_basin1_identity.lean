-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.cubic_stability_basin1_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:50:46.149321+00:00
-- url     : https://prove2.me/submissions/e2f17e53-9a27-4e68-9922-bd4f1e7ccb7a

theorem solution (n k : Int) :
    4 * (n * (n * n)) - 27 * (k * ((n - k) * (n - k))) =
      ((3 * k - n) * (3 * k - n)) * (4 * n - 3 * k) := by
  have hl : 27 * (k * ((n - k) * (n - k))) =
      27 * (k * (n * n)) - 54 * (k * (k * n)) + 27 * (k * (k * k)) := by
    have hsq : (n - k) * (n - k) = n * n - 2 * (k * n) + k * k := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n k]; omega
    rw [hsq, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have c1 : 27 * (k * (2 * (k * n))) = 54 * (k * (k * n)) := by
      rw [← Int.mul_assoc k 2 _, Int.mul_comm k 2, Int.mul_assoc 2 k _]; omega
    omega
  have hr : ((3 * k - n) * (3 * k - n)) * (4 * n - 3 * k) =
      4 * (n * (n * n)) - 27 * (k * (n * n)) + 54 * (k * (k * n)) - 27 * (k * (k * k)) := by
    have hsq : (3 * k - n) * (3 * k - n) = 9 * (k * k) - 6 * (k * n) + n * n := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have s1 : 3 * k * (3 * k) = 9 * (k * k) := by
        rw [Int.mul_assoc 3 k _, ← Int.mul_assoc k 3 _, Int.mul_comm k 3, Int.mul_assoc 3 k k]; omega
      have s2 : 3 * k * n = 3 * (k * n) := Int.mul_assoc 3 k n
      have s3 : n * (3 * k) = 3 * (k * n) := by rw [Int.mul_comm n (3 * k), s2]
      omega
    rw [hsq, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have r1 : 9 * (k * k) * (4 * n) = 36 * (k * (k * n)) := by
      calc 9 * (k * k) * (4 * n) = 9 * ((k * k) * (4 * n)) := Int.mul_assoc _ _ _
        _ = 9 * (4 * ((k * k) * n)) := by rw [← Int.mul_assoc (k * k) 4 n, Int.mul_comm (k * k) 4, Int.mul_assoc 4 (k * k) n]
        _ = 36 * (k * (k * n)) := by rw [Int.mul_assoc k k n]; omega
    have r2 : 6 * (k * n) * (4 * n) = 24 * (k * (n * n)) := by
      calc 6 * (k * n) * (4 * n) = 6 * ((k * n) * (4 * n)) := Int.mul_assoc _ _ _
        _ = 6 * (4 * ((k * n) * n)) := by rw [← Int.mul_assoc (k * n) 4 n, Int.mul_comm (k * n) 4, Int.mul_assoc 4 (k * n) n]
        _ = 24 * (k * (n * n)) := by rw [Int.mul_assoc k n n]; omega
    have r3 : n * n * (4 * n) = 4 * (n * (n * n)) := by
      rw [Int.mul_comm (n * n) (4 * n), Int.mul_assoc 4 n (n * n)]
    have r4 : 9 * (k * k) * (3 * k) = 27 * (k * (k * k)) := by
      calc 9 * (k * k) * (3 * k) = 9 * ((k * k) * (3 * k)) := Int.mul_assoc _ _ _
        _ = 9 * (3 * ((k * k) * k)) := by rw [← Int.mul_assoc (k * k) 3 k, Int.mul_comm (k * k) 3, Int.mul_assoc 3 (k * k) k]
        _ = 27 * (k * (k * k)) := by rw [Int.mul_comm (k * k) k]; omega
    have r5 : 6 * (k * n) * (3 * k) = 18 * (k * (k * n)) := by
      calc 6 * (k * n) * (3 * k) = 6 * ((k * n) * (3 * k)) := Int.mul_assoc _ _ _
        _ = 6 * (3 * ((k * n) * k)) := by rw [← Int.mul_assoc (k * n) 3 k, Int.mul_comm (k * n) 3, Int.mul_assoc 3 (k * n) k]
        _ = 18 * (k * (k * n)) := by rw [Int.mul_comm (k * n) k, ← Int.mul_assoc k k n, Int.mul_assoc k k n]; omega
    have r6 : n * n * (3 * k) = 3 * (k * (n * n)) := by
      rw [Int.mul_comm (n * n) (3 * k), Int.mul_assoc 3 k (n * n)]
    omega
  omega
