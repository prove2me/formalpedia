-- Prove2me | solution 1 for RecoverabilityGeometryV2.mds_centering_exact_gram_1d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:49:58.682175+00:00
-- url     : https://prove2.me/submissions/c29e3b69-a9a2-4331-8951-e0befaf1b4d9

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ
import Theorems.hex_1c.hex_99.Thm_RecoverabilityGeometryV2_int_sub_sq

open RecoverabilityGeometryV2

theorem solution (n xi xj S1 S2 : Int) :
    -(n * n * ((xi - xj) * (xi - xj))
      - n * (n * xi * xi - 2 * (xi * S1) + S2)
      - n * (n * xj * xj - 2 * (xj * S1) + S2)
      + (2 * (n * S2) - 2 * (S1 * S1)))
    = 2 * ((n * xi - S1) * (n * xj - S1)) := by
  have h1 := int_sub_sq xi xj
  have h2 : (n * xi - S1) * (n * xj - S1)
      = n * n * (xi * xj) - n * (xi * S1) - n * (xj * S1) + S1 * S1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : n * xi * (n * xj) = n * n * (xi * xj) := by
      calc n * xi * (n * xj) = n * (xi * (n * xj)) := by rw [Int.mul_assoc]
        _ = n * (n * (xi * xj)) := by
            congr 1
            calc xi * (n * xj) = (xi * n) * xj := by rw [← Int.mul_assoc]
              _ = (n * xi) * xj := by rw [Int.mul_comm xi n]
              _ = n * (xi * xj) := by rw [Int.mul_assoc]
        _ = n * n * (xi * xj) := by rw [← Int.mul_assoc]
    have hb : n * xi * S1 = n * (xi * S1) := by rw [Int.mul_assoc]
    have hc : S1 * (n * xj) = n * (xj * S1) := by
      calc S1 * (n * xj) = (n * xj) * S1 := by rw [Int.mul_comm]
        _ = n * (xj * S1) := by rw [Int.mul_assoc]
    rw [ha, hb, hc]
    omega
  rw [h1, h2]
  have hmul : n * n * (xi * xi - 2 * (xi * xj) + xj * xj)
      = n * n * (xi * xi) - 2 * (n * n * (xi * xj)) + n * n * (xj * xj) := by
    rw [Int.mul_add, Int.mul_sub]
    have c2 : n * n * (2 * (xi * xj)) = 2 * (n * n * (xi * xj)) := by
      calc n * n * (2 * (xi * xj)) = (n * n * 2) * (xi * xj) := by rw [← Int.mul_assoc]
        _ = (2 * (n * n)) * (xi * xj) := by rw [Int.mul_comm (n * n) 2]
        _ = 2 * (n * n * (xi * xj)) := by rw [Int.mul_assoc]
    rw [c2]
  have hr1 : n * (n * xi * xi - 2 * (xi * S1) + S2)
      = n * n * (xi * xi) - 2 * (n * (xi * S1)) + n * S2 := by
    rw [Int.mul_add, Int.mul_sub]
    have c1 : n * (n * xi * xi) = n * n * (xi * xi) := by
      calc n * (n * xi * xi) = n * (n * (xi * xi)) := by rw [Int.mul_assoc]
        _ = n * n * (xi * xi) := by rw [← Int.mul_assoc]
    have c2 : n * (2 * (xi * S1)) = 2 * (n * (xi * S1)) := by
      calc n * (2 * (xi * S1)) = (n * 2) * (xi * S1) := by rw [← Int.mul_assoc]
        _ = (2 * n) * (xi * S1) := by rw [Int.mul_comm n 2]
        _ = 2 * (n * (xi * S1)) := by rw [Int.mul_assoc]
    rw [c1, c2]
  have hr2 : n * (n * xj * xj - 2 * (xj * S1) + S2)
      = n * n * (xj * xj) - 2 * (n * (xj * S1)) + n * S2 := by
    rw [Int.mul_add, Int.mul_sub]
    have c1 : n * (n * xj * xj) = n * n * (xj * xj) := by
      calc n * (n * xj * xj) = n * (n * (xj * xj)) := by rw [Int.mul_assoc]
        _ = n * n * (xj * xj) := by rw [← Int.mul_assoc]
    have c2 : n * (2 * (xj * S1)) = 2 * (n * (xj * S1)) := by
      calc n * (2 * (xj * S1)) = (n * 2) * (xj * S1) := by rw [← Int.mul_assoc]
        _ = (2 * n) * (xj * S1) := by rw [Int.mul_comm n 2]
        _ = 2 * (n * (xj * S1)) := by rw [Int.mul_assoc]
    rw [c1, c2]
  rw [hmul, hr1, hr2]
  omega
