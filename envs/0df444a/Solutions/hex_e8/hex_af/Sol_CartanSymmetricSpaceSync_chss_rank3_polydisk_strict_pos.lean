-- Prove2me | solution 1 for CartanSymmetricSpaceSync.chss_rank3_polydisk_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:37:02.129837+00:00
-- url     : https://prove2.me/submissions/c6f1465c-c136-4611-a116-96d78e08b7dd

import Theorems.hex_33.hex_f8.Thm_CartanSymmetricSpaceSync_fourth_nonneg
import Theorems.hex_78.hex_82.Thm_CartanSymmetricSpaceSync_fourth_pos_of_ne_zero
import Theorems.hex_96.hex_ab.Thm_CartanSymmetricSpaceSync_sq_nonneg

open CartanSymmetricSpaceSync

theorem solution
    (s1 s2 s3 a : Int) (ha : 0 ≤ a) (hne : s1 ≠ 0 ∨ s2 ≠ 0 ∨ s3 ≠ 0) :
    0 < 8 * ((s1 * s1) * (s1 * s1)) + 8 * ((s2 * s2) * (s2 * s2)) + 8 * ((s3 * s3) * (s3 * s3)) +
        8 * a * ((s1 * s1) * (s2 * s2) + (s1 * s1) * (s3 * s3) + (s2 * s2) * (s3 * s3)) := by
  have h1 : 0 ≤ (s1 * s1) * (s1 * s1) := fourth_nonneg s1
  have h2 : 0 ≤ (s2 * s2) * (s2 * s2) := fourth_nonneg s2
  have h3 : 0 ≤ (s3 * s3) * (s3 * s3) := fourth_nonneg s3
  have hc12 : 0 ≤ (s1 * s1) * (s2 * s2) := Int.mul_nonneg (sq_nonneg s1) (sq_nonneg s2)
  have hc13 : 0 ≤ (s1 * s1) * (s3 * s3) := Int.mul_nonneg (sq_nonneg s1) (sq_nonneg s3)
  have hc23 : 0 ≤ (s2 * s2) * (s3 * s3) := Int.mul_nonneg (sq_nonneg s2) (sq_nonneg s3)
  have hcsum : 0 ≤ (s1 * s1) * (s2 * s2) + (s1 * s1) * (s3 * s3) + (s2 * s2) * (s3 * s3) := by omega
  have hc : 0 ≤ 8 * a * ((s1 * s1) * (s2 * s2) + (s1 * s1) * (s3 * s3) + (s2 * s2) * (s3 * s3)) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) ha) hcsum
  rcases hne with hne1 | hne2 | hne3
  · have hp1 : 0 < (s1 * s1) * (s1 * s1) := fourth_pos_of_ne_zero hne1
    omega
  · have hp2 : 0 < (s2 * s2) * (s2 * s2) := fourth_pos_of_ne_zero hne2
    omega
  · have hp3 : 0 < (s3 * s3) * (s3 * s3) := fourth_pos_of_ne_zero hne3
    omega
