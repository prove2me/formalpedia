-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.convex_comb_basin1_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:50:12.275456+00:00
-- url     : https://prove2.me/submissions/f1d52dde-828a-4dfc-9897-3ffe6c264642

theorem solution (n k m : Int) :
    (n - 2 * k) * (2 * k * (n * n) - 4 * m * k * n)
      + (2 * k) * (2 * m * (n * n) - 4 * m * k * n + k * k * n)
      = 2 * k * ((n - k) * (n - k)) * n := by
  have h1 : (n - 2 * k) * (2 * k * (n * n) - 4 * m * k * n) =
      2 * (k * (n * (n * n))) - 4 * (m * (k * (n * n)))
      - 4 * (k * (k * (n * n))) + 8 * (m * (k * (k * n))) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : n * (2 * k * (n * n)) = 2 * (k * (n * (n * n))) := by
      calc n * (2 * k * (n * n)) = (2 * k * (n * n)) * n := Int.mul_comm _ _
        _ = 2 * k * ((n * n) * n) := Int.mul_assoc _ _ _
        _ = 2 * (k * ((n * n) * n)) := Int.mul_assoc _ _ _
        _ = 2 * (k * (n * (n * n))) := by rw [Int.mul_comm (n * n) n]
    have a2 : n * (4 * m * k * n) = 4 * (m * (k * (n * n))) := by
      calc n * (4 * m * k * n) = (4 * m * k * n) * n := Int.mul_comm _ _
        _ = 4 * m * k * (n * n) := Int.mul_assoc _ _ _
        _ = 4 * m * (k * (n * n)) := Int.mul_assoc _ _ _
        _ = 4 * (m * (k * (n * n))) := Int.mul_assoc _ _ _
    have a3 : 2 * k * (2 * k * (n * n)) = 4 * (k * (k * (n * n))) := by
      calc 2 * k * (2 * k * (n * n)) = 2 * (k * (2 * (k * (n * n)))) := by
            rw [Int.mul_assoc 2 k _, Int.mul_assoc 2 k (n * n)]
        _ = 2 * (2 * (k * (k * (n * n)))) := by
            rw [← Int.mul_assoc k 2 _, Int.mul_comm k 2, Int.mul_assoc 2 k _]
        _ = 4 * (k * (k * (n * n))) := by omega
    have a4 : 2 * k * (4 * m * k * n) = 8 * (m * (k * (k * n))) := by
      calc 2 * k * (4 * m * k * n) = 2 * (k * (4 * (m * (k * n)))) := by
            rw [Int.mul_assoc 2 k _, Int.mul_assoc 4 m k, Int.mul_assoc 4 (m * k) n, Int.mul_assoc m k n]
        _ = 2 * (4 * (k * (m * (k * n)))) := by
            rw [← Int.mul_assoc k 4 _, Int.mul_comm k 4, Int.mul_assoc 4 k _]
        _ = 8 * (k * (m * (k * n))) := by omega
        _ = 8 * (m * (k * (k * n))) := by
            rw [← Int.mul_assoc k m _, Int.mul_comm k m, Int.mul_assoc m k _]
    omega
  have h2 : (2 * k) * (2 * m * (n * n) - 4 * m * k * n + k * k * n) =
      4 * (m * (k * (n * n))) - 8 * (m * (k * (k * n))) + 2 * (k * (k * (k * n))) := by
    rw [Int.mul_add, Int.mul_sub]
    have b1 : 2 * k * (2 * m * (n * n)) = 4 * (m * (k * (n * n))) := by
      calc 2 * k * (2 * m * (n * n)) = 2 * (k * (2 * (m * (n * n)))) := by
            rw [Int.mul_assoc 2 k _, Int.mul_assoc 2 m (n * n)]
        _ = 2 * (2 * (k * (m * (n * n)))) := by
            rw [← Int.mul_assoc k 2 _, Int.mul_comm k 2, Int.mul_assoc 2 k _]
        _ = 4 * (k * (m * (n * n))) := by omega
        _ = 4 * (m * (k * (n * n))) := by
            rw [← Int.mul_assoc k m _, Int.mul_comm k m, Int.mul_assoc m k _]
    have b2 : 2 * k * (4 * m * k * n) = 8 * (m * (k * (k * n))) := by
      calc 2 * k * (4 * m * k * n) = 2 * (k * (4 * (m * (k * n)))) := by
            rw [Int.mul_assoc 2 k _, Int.mul_assoc 4 m k, Int.mul_assoc 4 (m * k) n, Int.mul_assoc m k n]
        _ = 2 * (4 * (k * (m * (k * n)))) := by
            rw [← Int.mul_assoc k 4 _, Int.mul_comm k 4, Int.mul_assoc 4 k _]
        _ = 8 * (k * (m * (k * n))) := by omega
        _ = 8 * (m * (k * (k * n))) := by
            rw [← Int.mul_assoc k m _, Int.mul_comm k m, Int.mul_assoc m k _]
    have b3 : 2 * k * (k * k * n) = 2 * (k * (k * (k * n))) := by
      rw [Int.mul_assoc 2 k _, Int.mul_assoc k k n]
    omega
  have hr : 2 * k * ((n - k) * (n - k)) * n =
      2 * (k * (n * (n * n))) - 4 * (k * (k * (n * n))) + 2 * (k * (k * (k * n))) := by
    have hsq : (n - k) * (n - k) = n * n - 2 * (k * n) + k * k := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n k]; omega
    rw [hsq, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
    have c1 : 2 * k * (n * n) * n = 2 * (k * (n * (n * n))) := by
      rw [Int.mul_assoc (2 * k) (n * n) n, Int.mul_comm (n * n) n, Int.mul_assoc 2 k _]
    have c2 : 2 * k * (2 * (k * n)) * n = 4 * (k * (k * (n * n))) := by
      calc 2 * k * (2 * (k * n)) * n = 2 * (k * (2 * (k * n))) * n := by rw [Int.mul_assoc 2 k _]
        _ = 2 * (2 * (k * (k * n))) * n := by rw [← Int.mul_assoc k 2 _, Int.mul_comm k 2, Int.mul_assoc 2 k _]
        _ = (2 * 2) * (k * (k * n)) * n := by rw [← Int.mul_assoc 2 2 _]
        _ = 4 * (k * (k * n)) * n := rfl
        _ = 4 * (k * (k * (n * n))) := by
            rw [Int.mul_assoc 4 _ n, Int.mul_assoc k _ n, Int.mul_assoc k n n]
    have c3 : 2 * k * (k * k) * n = 2 * (k * (k * (k * n))) := by
      rw [Int.mul_assoc (2 * k) (k * k) n, Int.mul_assoc k k n, Int.mul_assoc 2 k _]
    omega
  omega
