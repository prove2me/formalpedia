-- Prove2me | solution 1 for CliffordSchurWeyl.thm43_all_nm_Tm_strict_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:38:21.65269+00:00
-- url     : https://prove2.me/submissions/81255551-d9ee-4ce1-b3a5-afac089925c6

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD
import Theorems.hex_b2.hex_f8.Thm_CliffordSchurWeyl_mul_cp
import Theorems.hex_86.hex_f4.Thm_CliffordSchurWeyl_mul_sub_sq
import Theorems.hex_56.hex_67.Thm_CliffordSchurWeyl_sq_nonneg

open CliffordSchurWeyl

theorem solution (d a b Q : Int) (hd : 8 ≤ d) (hQ : 0 < Q)
    (hba : 3 * b ≤ 2 * a) (hda : 3 * Q ≤ d * a) (hdb : Q ≤ d * b) :
    (0 < (d + 3) * (d * d * (d * a) + 3 * (d * (d * b))) - 4 * (d + 1) * (d + 2) * Q) ∧
    (0 < 3 * (d * d * d) * (d + 2) * a - 3 * (d * d) * (d + 3) * (d - 2) * b - 12 * d * (d + 1) * Q) ∧
    (0 < 3 * (d * d * d) * (d - 2) * a - 3 * (d * d) * (d - 3) * (d + 2) * b - 12 * d * (d - 1) * Q) := by
  have hd_pos : 0 < d := by omega
  have hdd_pos : 0 < d * d := Int.mul_pos hd_pos hd_pos
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 3 * (d * d) * Q ≤ d * d * (d * a) := by
      have hm := Int.mul_le_mul_of_nonneg_left hda (by omega : 0 ≤ d * d)
      have hl : d * d * (3 * Q) = 3 * (d * d) * Q := by ac_rfl
      rw [hl] at hm; exact hm
    have h2 : d * Q ≤ d * (d * b) := Int.mul_le_mul_of_nonneg_left hdb (by omega)
    have hsum : (3 * (d * d) + 3 * d) * Q ≤ d * d * (d * a) + 3 * (d * (d * b)) := by
      rw [Int.add_mul]
      have c1 : 3 * d * Q = 3 * (d * Q) := by ac_rfl
      rw [c1]; omega
    have hmul := Int.mul_le_mul_of_nonneg_left hsum (by omega : 0 ≤ d + 3)
    have hid : (d + 3) * ((3 * (d * d) + 3 * d) * Q) - 4 * (d + 1) * (d + 2) * Q =
        (3 * (d * d * d) + 8 * (d * d) - 3 * d - 8) * Q := by
      have hL : (d + 3) * ((3 * (d * d) + 3 * d) * Q) = ((d + 3) * (3 * (d * d) + 3 * d)) * Q := by ac_rfl
      rw [hL, ← Int.sub_mul]
      congr 1
      simp only [Int.add_mul, Int.mul_add]
      have c1 : d * (3 * (d * d)) = 3 * (d * d * d) := by ac_rfl
      have c2 : d * (3 * d) = 3 * (d * d) := by ac_rfl
      have c3 : 4 * d * d = 4 * (d * d) := by ac_rfl
      rw [c1, c2, c3]; omega
    have hpoly : 0 < 3 * (d * d * d) + 8 * (d * d) - 3 * d - 8 := by
      have hdd : 64 ≤ d * d := Int.mul_le_mul hd hd (by omega) (by omega)
      have hddd : 512 ≤ d * d * d := Int.mul_le_mul hdd hd (by omega) (by omega)
      have hlin : 3 * d + 8 < 8 * (d * d) := by
        have : 8 * d ≤ d * d := Int.mul_le_mul_of_nonneg_right hd (by omega)
        omega
      omega
    have hpos : 0 < (3 * (d * d * d) + 8 * (d * d) - 3 * d - 8) * Q := Int.mul_pos hpoly hQ
    omega
  · have hcoef_b : 0 ≤ d * d * (d + 3) * (d - 2) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have hbm := Int.mul_le_mul_of_nonneg_left hba hcoef_b
    have hba_eq : d * d * (d + 3) * (d - 2) * (3 * b) = 3 * (d * d) * (d + 3) * (d - 2) * b := by ac_rfl
    have haa_eq : d * d * (d + 3) * (d - 2) * (2 * a) = 2 * (d * d) * (d + 3) * (d - 2) * a := by ac_rfl
    rw [hba_eq, haa_eq] at hbm
    have hdiff_a : 3 * (d * d * d) * (d + 2) * a - 2 * (d * d) * (d + 3) * (d - 2) * a =
        (d * (d * d + 4 * d + 12)) * (d * a) := by
      have hR : d * (d * d + 4 * d + 12) * (d * a) = (d * d * (d * d + 4 * d + 12)) * a := by ac_rfl
      rw [hR, ← Int.sub_mul]
      congr 1
      simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
      have c1 : 3 * (d * d * d) * d = 3 * (d * d * d * d) := by ac_rfl
      have c2 : 3 * (d * d * d) * 2 = 6 * (d * d * d) := by ac_rfl
      have c3 : 2 * (d * d) * d * d = 2 * (d * d * d * d) := by ac_rfl
      have c4 : 2 * (d * d) * d * 2 = 4 * (d * d * d) := by
        calc 2 * (d * d) * d * 2 = (2 * 2) * (d * d * d) := by ac_rfl
          _ = 4 * (d * d * d) := rfl
      have c5 : 2 * (d * d) * 3 * d = 6 * (d * d * d) := by
        calc 2 * (d * d) * 3 * d = (2 * 3) * (d * d * d) := by ac_rfl
          _ = 6 * (d * d * d) := rfl
      have c6 : 2 * (d * d) * 3 * 2 = 12 * (d * d) := by
        calc 2 * (d * d) * 3 * 2 = (2 * 3 * 2) * (d * d) := by ac_rfl
          _ = 12 * (d * d) := rfl
      have c7 : d * d * (d * d) = d * d * d * d := by ac_rfl
      have c8 : d * d * (4 * d) = 4 * (d * d * d) := by ac_rfl
      have c9 : d * d * 12 = 12 * (d * d) := by ac_rfl
      rw [c1, c2, c3, c4, c5, c6, c7, c8, c9]; omega
    have hfac_pos : 0 ≤ d * (d * d + 4 * d + 12) := Int.mul_nonneg (by omega) (by omega)
    have hda_m := Int.mul_le_mul_of_nonneg_left hda hfac_pos
    have hrem : d * (d * d + 4 * d + 12) * (3 * Q) - 12 * d * (d + 1) * Q =
        (3 * (d * d * d) + 24 * d) * Q := by
      have hL : d * (d * d + 4 * d + 12) * (3 * Q) = (3 * d * (d * d + 4 * d + 12)) * Q := by ac_rfl
      rw [hL, ← Int.sub_mul]
      congr 1
      simp only [Int.mul_add]
      have c1 : 3 * d * (d * d) = 3 * (d * d * d) := by ac_rfl
      have c2 : 3 * d * (4 * d) = 12 * (d * d) := by rw [mul_cp]; rfl
      have c3 : 12 * d * d = 12 * (d * d) := by ac_rfl
      rw [c1, c2, c3]; omega
    have hpos_p : 0 < (3 * (d * d * d) + 24 * d) * Q := by
      have hddd : 0 < d * d * d := Int.mul_pos hdd_pos hd_pos
      exact Int.mul_pos (by omega) hQ
    omega
  · have hcoef_b : 0 ≤ d * d * (d - 3) * (d + 2) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have hbm := Int.mul_le_mul_of_nonneg_left hba hcoef_b
    have hba_eq : d * d * (d - 3) * (d + 2) * (3 * b) = 3 * (d * d) * (d - 3) * (d + 2) * b := by ac_rfl
    have haa_eq : d * d * (d - 3) * (d + 2) * (2 * a) = 2 * (d * d) * (d - 3) * (d + 2) * a := by ac_rfl
    rw [hba_eq, haa_eq] at hbm
    have hdiff_a : 3 * (d * d * d) * (d - 2) * a - 2 * (d * d) * (d - 3) * (d + 2) * a =
        (d * (d * d - 4 * d + 12)) * (d * a) := by
      have hR : d * (d * d - 4 * d + 12) * (d * a) = (d * d * (d * d - 4 * d + 12)) * a := by ac_rfl
      rw [hR, ← Int.sub_mul]
      congr 1
      simp only [Int.sub_mul, Int.mul_add, Int.mul_sub]
      have c1 : 3 * (d * d * d) * d = 3 * (d * d * d * d) := by ac_rfl
      have c2 : 3 * (d * d * d) * 2 = 6 * (d * d * d) := by ac_rfl
      have c3 : 2 * (d * d) * d * d = 2 * (d * d * d * d) := by ac_rfl
      have c4 : 2 * (d * d) * d * 2 = 4 * (d * d * d) := by
        calc 2 * (d * d) * d * 2 = (2 * 2) * (d * d * d) := by ac_rfl
          _ = 4 * (d * d * d) := rfl
      have c5 : 2 * (d * d) * 3 * d = 6 * (d * d * d) := by
        calc 2 * (d * d) * 3 * d = (2 * 3) * (d * d * d) := by ac_rfl
          _ = 6 * (d * d * d) := rfl
      have c6 : 2 * (d * d) * 3 * 2 = 12 * (d * d) := by
        calc 2 * (d * d) * 3 * 2 = (2 * 3 * 2) * (d * d) := by ac_rfl
          _ = 12 * (d * d) := rfl
      have c7 : d * d * (d * d) = d * d * d * d := by ac_rfl
      have c8 : d * d * (4 * d) = 4 * (d * d * d) := by ac_rfl
      have c9 : d * d * 12 = 12 * (d * d) := by ac_rfl
      rw [c1, c2, c3, c4, c5, c6, c7, c8, c9]; omega
    have hfac_pos : 0 ≤ d * (d * d - 4 * d + 12) := by
      have hsq := sq_nonneg (d - 2)
      have hrew : d * d - 4 * d + 12 = (d - 2) * (d - 2) + 8 := by rw [mul_sub_sq d 2]; omega
      exact Int.mul_nonneg (by omega) (by omega)
    have hda_m := Int.mul_le_mul_of_nonneg_left hda hfac_pos
    have hrem : d * (d * d - 4 * d + 12) * (3 * Q) - 12 * d * (d - 1) * Q =
        (3 * d * ((d - 4) * (d - 4))) * Q := by
      have hL : d * (d * d - 4 * d + 12) * (3 * Q) = (3 * d * (d * d - 4 * d + 12)) * Q := by ac_rfl
      rw [hL, ← Int.sub_mul]
      congr 1
      rw [mul_sub_sq d 4]
      simp only [Int.mul_add, Int.mul_sub]
      have c1 : 3 * d * (4 * d) = 12 * (d * d) := by rw [mul_cp]; rfl
      have c2 : 12 * d * d = 12 * (d * d) := by ac_rfl
      have c3 : 3 * d * (2 * (d * 4)) = 24 * (d * d) := by
        calc 3 * d * (2 * (d * 4)) = (3 * 2 * 4) * (d * d) := by ac_rfl
          _ = 24 * (d * d) := rfl
      rw [c1, c2, c3]; omega
    have hpos_p : 0 < (3 * d * ((d - 4) * (d - 4))) * Q := by
      have h4 : 0 < (d - 4) * (d - 4) := Int.mul_pos (by omega) (by omega)
      exact Int.mul_pos (Int.mul_pos (by omega) h4) hQ
    omega
