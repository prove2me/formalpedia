-- Prove2me | solution 1 for Airr_994VCY.OV100.five_vec_Pdiag_beats_Uspec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:31:15.170895+00:00
-- url     : https://prove2.me/submissions/8fea2b29-cbe6-4b12-81d1-c22f90d1d5e3

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY
import Theorems.hex_4e.hex_fe.Thm_Airr_994VCY_OV100_sq_nonneg

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (D L : Int) (hD : 0 < D) (hlo : 11 * D ≤ 6 * L) (hhi : L ≤ 2 * D) :
    let u := 2 * D - L
    let Qden := (2 * L - 5 * D) * (2 * L - 5 * D) + 8 * (D * D)
    let P_num := -12 * ((4 * L - 5 * D) * (4 * L - 5 * D)) + 31 * L * (4 * L - 5 * D) - 9 * (L * L)
    let U_num := 5 * D * Qden + 20 * L * (5 * D - L) * D - 8 * L * Qden
    P_num * Qden - 9 * L * U_num =
      5 * u * (12 * D * D * D + 11 * u * D * D - 248 * u * u * D - 4 * u * u * u) ∧
    0 < 12 * D * D * D + 11 * u * D * D - 248 * u * u * D - 4 * u * u * u ∧
    9 * L * U_num ≤ P_num * Qden := by
  dsimp only
  have hu0 : 0 ≤ 2 * D - L := by omega
  have hu6 : 6 * (2 * D - L) ≤ D := by omega
  have hid :
      (-12 * ((4 * L - 5 * D) * (4 * L - 5 * D)) + 31 * L * (4 * L - 5 * D) - 9 * (L * L)) *
        ((2 * L - 5 * D) * (2 * L - 5 * D) + 8 * (D * D)) -
      9 * L * (5 * D * ((2 * L - 5 * D) * (2 * L - 5 * D) + 8 * (D * D)) +
               20 * L * (5 * D - L) * D -
               8 * L * ((2 * L - 5 * D) * (2 * L - 5 * D) + 8 * (D * D))) =
      5 * (2 * D - L) * (12 * D * D * D + 11 * (2 * D - L) * D * D -
        248 * (2 * D - L) * (2 * D - L) * D - 4 * (2 * D - L) * (2 * D - L) * (2 * D - L)) := by
    have sw : ∀ t : Int, L * (D * t) = D * (L * t) := fun t => Int.mul_left_comm L D t
    have c1 : L * D = D * L := Int.mul_comm L D
    have kD2 : ∀ t : Int, D * (2 * t) = 2 * (D * t) := fun t => Int.mul_left_comm D 2 t
    have kD4 : ∀ t : Int, D * (4 * t) = 4 * (D * t) := fun t => Int.mul_left_comm D 4 t
    have kD5 : ∀ t : Int, D * (5 * t) = 5 * (D * t) := fun t => Int.mul_left_comm D 5 t
    have kD8 : ∀ t : Int, D * (8 * t) = 8 * (D * t) := fun t => Int.mul_left_comm D 8 t
    have kD11 : ∀ t : Int, D * (11 * t) = 11 * (D * t) := fun t => Int.mul_left_comm D 11 t
    have kD12 : ∀ t : Int, D * (12 * t) = 12 * (D * t) := fun t => Int.mul_left_comm D 12 t
    have kD248 : ∀ t : Int, D * (248 * t) = 248 * (D * t) := fun t => Int.mul_left_comm D 248 t
    have kL2 : ∀ t : Int, L * (2 * t) = 2 * (L * t) := fun t => Int.mul_left_comm L 2 t
    have kL4 : ∀ t : Int, L * (4 * t) = 4 * (L * t) := fun t => Int.mul_left_comm L 4 t
    have kL5 : ∀ t : Int, L * (5 * t) = 5 * (L * t) := fun t => Int.mul_left_comm L 5 t
    have kL8 : ∀ t : Int, L * (8 * t) = 8 * (L * t) := fun t => Int.mul_left_comm L 8 t
    have kL11 : ∀ t : Int, L * (11 * t) = 11 * (L * t) := fun t => Int.mul_left_comm L 11 t
    have kL12 : ∀ t : Int, L * (12 * t) = 12 * (L * t) := fun t => Int.mul_left_comm L 12 t
    have kL20 : ∀ t : Int, L * (20 * t) = 20 * (L * t) := fun t => Int.mul_left_comm L 20 t
    have kL248 : ∀ t : Int, L * (248 * t) = 248 * (L * t) := fun t => Int.mul_left_comm L 248 t
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc,
      kD2, kD4, kD5, kD8, kD11, kD12, kD248, kL2, kL4, kL5, kL8, kL11, kL12, kL20, kL248, sw, c1]
    omega
  have hCpos : 0 < 12 * D * D * D + 11 * (2 * D - L) * D * D -
      248 * (2 * D - L) * (2 * D - L) * D - 4 * (2 * D - L) * (2 * D - L) * (2 * D - L) := by
    have haux : ∀ u : Int, 0 ≤ u → 6 * u ≤ D →
        0 < 12 * D * D * D + 11 * u * D * D - 248 * u * u * D - 4 * u * u * u := by
      intro u hu0' hu6'
      have hDD : 0 < D * D := Int.mul_pos hD hD
      have hDDD : 0 < D * D * D := Int.mul_pos hDD hD
      have hu2 : 36 * (u * u) ≤ D * D := by
        have h1 : (6 * u) * (6 * u) ≤ D * D :=
          Int.le_trans (Int.mul_le_mul_of_nonneg_left hu6' (by omega))
            (Int.mul_le_mul_of_nonneg_right hu6' (by omega))
        have h2 : (6 * u) * (6 * u) = 36 * (u * u) := by
          rw [Int.mul_assoc, Int.mul_left_comm u 6 u, ← Int.mul_assoc]; rfl
        omega
      have hu3 : 216 * (u * u * u) ≤ D * D * D := by
        have h1 : (36 * (u * u)) * (6 * u) ≤ (D * D) * D :=
          Int.le_trans (Int.mul_le_mul_of_nonneg_left hu6' (Int.mul_nonneg (by decide) (sq_nonneg u)))
            (Int.mul_le_mul_of_nonneg_right hu2 (by omega))
        have h2 : (36 * (u * u)) * (6 * u) = 216 * (u * u * u) := by
          rw [Int.mul_assoc, Int.mul_left_comm (u * u) 6 u, ← Int.mul_assoc]; rfl
        omega
      have hu2D : 36 * (u * u * D) ≤ D * D * D := by
        have h1 := Int.mul_le_mul_of_nonneg_right hu2 (show 0 ≤ D by omega)
        rw [Int.mul_assoc] at h1; exact h1
      have huDD : 0 ≤ u * D * D := Int.mul_nonneg (Int.mul_nonneg hu0' (by omega)) (by omega)
      have m1 : 12 * D * D * D = 12 * (D * D * D) := by rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc D D D]
      have m2 : 11 * u * D * D = 11 * (u * D * D) := by rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc u D D]
      have m3 : 248 * u * u * D = 248 * (u * u * D) := by rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc u u D]
      have m4 : 4 * u * u * u = 4 * (u * u * u) := by rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc u u u]
      rw [m1, m2, m3, m4]
      omega
    exact haux (2 * D - L) hu0 hu6
  have hprod : 0 ≤ 5 * (2 * D - L) * (12 * D * D * D + 11 * (2 * D - L) * D * D -
      248 * (2 * D - L) * (2 * D - L) * D - 4 * (2 * D - L) * (2 * D - L) * (2 * D - L)) :=
    Int.mul_nonneg (by omega) (by omega)
  exact ⟨hid, hCpos, by omega⟩
