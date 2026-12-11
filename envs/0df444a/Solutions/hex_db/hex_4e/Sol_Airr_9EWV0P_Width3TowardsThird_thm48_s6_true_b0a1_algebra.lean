-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm48_s6_true_b0a1_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:35:38.711723+00:00
-- url     : https://prove2.me/submissions/40f49e17-fb64-41b7-99de-5d6da0c3e2c1

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (q z y v1 qbc t : Int) :
    (1 - q) * (y + v1 + qbc + 2 * t) + (1 - q) * (qbc + t) + (q - (1 - q) * z) * y
    = y + (1 - q) * (v1 + 2 * qbc - z * y + 3 * t) := by
  have h1 : (q - (1 - q) * z) * y = q * y - (1 - q) * (z * y) := by
    rw [Int.sub_mul, Int.mul_assoc]
  have h2 : (1 - q) * (y + v1 + qbc + 2 * t) + (1 - q) * (qbc + t)
      = (1 - q) * (y + v1 + 2 * qbc + 3 * t) := by
    rw [← Int.mul_add]; congr 1; omega
  have h3 : (1 - q) * (y + v1 + 2 * qbc + 3 * t)
      = (1 - q) * y + (1 - q) * (v1 + 2 * qbc + 3 * t) := by
    rw [← Int.mul_add]; congr 1; omega
  have h4 : (1 - q) * (v1 + 2 * qbc - z * y + 3 * t)
      = (1 - q) * (v1 + 2 * qbc + 3 * t) - (1 - q) * (z * y) := by
    rw [← Int.mul_sub]; congr 1; omega
  have h5 : (1 - q) * y + q * y = y := by
    rw [← Int.add_mul, show (1 - q) + q = 1 by omega, Int.one_mul]
  rw [h2, h3, h1, h4]; omega
