-- Prove2me | solution 1 for RecoverabilityGeometryV2.mds_centering_exact_gram_2d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:50:15.520049+00:00
-- url     : https://prove2.me/submissions/5d2ee2ba-7d57-4c39-af26-6b2918b411cb

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ
import Theorems.hex_e2.hex_c5.Thm_RecoverabilityGeometryV2_mds_centering_exact_gram_1d

open RecoverabilityGeometryV2

theorem solution (n xi xj yi yj Sx1 Sx2 Sy1 Sy2 : Int) :
    -(n * n * ((xi - xj) * (xi - xj) + (yi - yj) * (yi - yj))
      - n * ((n * xi * xi - 2 * (xi * Sx1) + Sx2) + (n * yi * yi - 2 * (yi * Sy1) + Sy2))
      - n * ((n * xj * xj - 2 * (xj * Sx1) + Sx2) + (n * yj * yj - 2 * (yj * Sy1) + Sy2))
      + ((2 * (n * Sx2) - 2 * (Sx1 * Sx1)) + (2 * (n * Sy2) - 2 * (Sy1 * Sy1))))
    = 2 * ((n * xi - Sx1) * (n * xj - Sx1)) + 2 * ((n * yi - Sy1) * (n * yj - Sy1)) := by
  have hx := mds_centering_exact_gram_1d n xi xj Sx1 Sx2
  have hy := mds_centering_exact_gram_1d n yi yj Sy1 Sy2
  have e1 : n * n * ((xi - xj) * (xi - xj) + (yi - yj) * (yi - yj))
      = n * n * ((xi - xj) * (xi - xj)) + n * n * ((yi - yj) * (yi - yj)) := Int.mul_add _ _ _
  have e2 : n * ((n * xi * xi - 2 * (xi * Sx1) + Sx2) + (n * yi * yi - 2 * (yi * Sy1) + Sy2))
      = n * (n * xi * xi - 2 * (xi * Sx1) + Sx2) + n * (n * yi * yi - 2 * (yi * Sy1) + Sy2) := Int.mul_add _ _ _
  have e3 : n * ((n * xj * xj - 2 * (xj * Sx1) + Sx2) + (n * yj * yj - 2 * (yj * Sy1) + Sy2))
      = n * (n * xj * xj - 2 * (xj * Sx1) + Sx2) + n * (n * yj * yj - 2 * (yj * Sy1) + Sy2) := Int.mul_add _ _ _
  rw [e1, e2, e3]
  omega
