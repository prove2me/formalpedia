-- Prove2me | solution 1 for HarmonicFrameUncertainty.fejer_sin_kernel_comparison_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:47:02.835757+00:00
-- url     : https://prove2.me/submissions/7dad604a-0f64-4189-8348-da6a03795a80

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT
import Theorems.hex_7b.hex_2d.Thm_HarmonicFrameUncertainty_int_lt_or_ge
import Theorems.hex_d3.hex_94.Thm_HarmonicFrameUncertainty_int_sq_nonneg

open HarmonicFrameUncertainty

theorem solution (D U S P : Int)
    (hD : 0 < D) (hU : 0 < U)
    (hUP : 4 * (U * U) ≤ P * P)
    (hP12 : P * P < 12 * (D * D))
    (hs_lb : U * (6 * (D * D) - U * U) ≤ 6 * (D * D) * S) :
    3 * (D * D) * (U * U) - (U * U) * (U * U) ≤ 3 * (D * D) * (S * S) ∧
    (12 * (D * D) - P * P) * (U * U - S * S) ≤ 4 * (U * U) * (S * S) := by
  have hD2_pos : 0 < D * D := Int.mul_pos hD hD
  have hU2_lt : U * U < 3 * (D * D) := by omega
  have hfac_pos : 0 < 6 * (D * D) - U * U := by omega
  have hLHS_pos : 0 ≤ U * (6 * (D * D) - U * U) := Int.mul_nonneg (by omega) (by omega)
  have hsq_le : (U * (6 * (D * D) - U * U)) * (U * (6 * (D * D) - U * U)) ≤
      (6 * (D * D) * S) * (6 * (D * D) * S) :=
    Int.mul_le_mul hs_lb hs_lb hLHS_pos (Int.le_trans hLHS_pos hs_lb)
  have hdrop :
      12 * (D * D) * (3 * (D * D) * (U * U) - (U * U) * (U * U)) ≤
        (U * (6 * (D * D) - U * U)) * (U * (6 * (D * D) - U * U)) := by
    let X := D * D
    let Y := U * U
    have hexp :
        (U * (6 * X - Y)) * (U * (6 * X - Y)) =
          12 * X * (3 * X * Y - Y * Y) + Y * (Y * Y) := by
      have a1 : (U * (6 * X - Y)) * (U * (6 * X - Y)) = Y * ((6 * X - Y) * (6 * X - Y)) := by
        calc
          (U * (6 * X - Y)) * (U * (6 * X - Y))
              = (U * U) * ((6 * X - Y) * (6 * X - Y)) := by
                rw [Int.mul_assoc, ← Int.mul_assoc (6 * X - Y) U (6 * X - Y),
                    Int.mul_comm (6 * X - Y) U, Int.mul_assoc U (6 * X - Y) (6 * X - Y),
                    ← Int.mul_assoc]
          _ = Y * ((6 * X - Y) * (6 * X - Y)) := rfl
      have a2 : (6 * X - Y) * (6 * X - Y) = 36 * (X * X) - 12 * (X * Y) + Y * Y := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have b1 : 6 * X * (6 * X) = 36 * (X * X) := by
          rw [Int.mul_assoc 6 X (6 * X), Int.mul_comm X (6 * X),
              Int.mul_assoc 6 X X, ← Int.mul_assoc 6 6]; rfl
        have b2 : 6 * X * Y = 6 * (X * Y) := Int.mul_assoc _ _ _
        have b3 : Y * (6 * X) = 6 * (X * Y) := by
          rw [Int.mul_comm Y (6 * X), Int.mul_assoc]
        omega
      rw [a1, a2, Int.mul_add, Int.mul_sub, Int.mul_sub]
      have c1 : Y * (36 * (X * X)) = 12 * X * (3 * X * Y) := by
        calc
          Y * (36 * (X * X)) = 36 * (X * X * Y) := by
            rw [Int.mul_comm Y, Int.mul_assoc]
          _ = (12 * 3) * (X * X * Y) := rfl
          _ = 12 * (3 * (X * X * Y)) := Int.mul_assoc 12 3 _
          _ = 12 * X * (3 * X * Y) := by
            rw [Int.mul_assoc 12 X (3 * X * Y), ← Int.mul_assoc X (3 * X) Y,
                Int.mul_comm X (3 * X), Int.mul_assoc 3 X X, Int.mul_assoc 3 (X * X) Y]
      have c2 : Y * (12 * (X * Y)) = 12 * X * (Y * Y) := by
        calc
          Y * (12 * (X * Y)) = 12 * (X * Y * Y) := by rw [Int.mul_comm Y, Int.mul_assoc]
          _ = 12 * X * (Y * Y) := by rw [Int.mul_assoc 12 X, Int.mul_assoc X Y Y]
      omega
    have hY3 : 0 ≤ Y * (Y * Y) := Int.mul_nonneg (int_sq_nonneg U) (int_sq_nonneg (U * U))
    change 12 * X * (3 * X * Y - Y * Y) ≤ (U * (6 * X - Y)) * (U * (6 * X - Y))
    rw [hexp]; omega
  have hR : (6 * (D * D) * S) * (6 * (D * D) * S) = 12 * (D * D) * (3 * (D * D) * (S * S)) := by
    let X := D * D
    change (6 * X * S) * (6 * X * S) = 12 * X * (3 * X * (S * S))
    calc
      (6 * X * S) * (6 * X * S)
          = (6 * X) * (6 * X) * (S * S) := by
            rw [Int.mul_assoc, ← Int.mul_assoc S (6 * X) S, Int.mul_comm S (6 * X),
                Int.mul_assoc (6 * X) S S, ← Int.mul_assoc]
      _ = 36 * (X * X) * (S * S) := by
            have b : (6 * X) * (6 * X) = 36 * (X * X) := by
              rw [Int.mul_assoc 6 X (6 * X), Int.mul_comm X (6 * X),
                  Int.mul_assoc 6 X X, ← Int.mul_assoc 6 6]; rfl
            rw [b]
      _ = (12 * 3) * (X * X) * (S * S) := rfl
      _ = 12 * X * (3 * X * (S * S)) := by
            rw [Int.mul_assoc 12 X, ← Int.mul_assoc X (3 * X) (S * S),
                Int.mul_comm X (3 * X), Int.mul_assoc 3 X X,
                Int.mul_assoc 12 3 (X * X), Int.mul_assoc 12 (3 * (X * X)) (S * S),
                Int.mul_assoc 3 (X * X) (S * S)]
  have h12X_pos : 0 < 12 * (D * D) := by omega
  have hpart1 : 3 * (D * D) * (U * U) - (U * U) * (U * U) ≤ 3 * (D * D) * (S * S) := by
    have hcomb := Int.le_trans hdrop hsq_le
    rw [hR] at hcomb
    rcases int_lt_or_ge (3 * (D * D) * (S * S)) (3 * (D * D) * (U * U) - (U * U) * (U * U)) with hlt | hge
    · have hneg : 12 * (D * D) * (3 * (D * D) * (S * S) -
          (3 * (D * D) * (U * U) - (U * U) * (U * U))) < 0 :=
        Int.mul_neg_of_pos_of_neg h12X_pos (by omega)
      rw [Int.mul_sub] at hneg
      omega
    · exact hge
  refine ⟨hpart1, ?_⟩
  have hkey : (3 * (D * D) - U * U) * (U * U - S * S) ≤ (U * U) * (S * S) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rcases int_lt_or_ge (S * S) (U * U) with hSU | hUS
  · have hcoef : 12 * (D * D) - P * P ≤ 4 * (3 * (D * D) - U * U) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hcoef (by omega : 0 ≤ U * U - S * S)
    have h4 : 4 * ((3 * (D * D) - U * U) * (U * U - S * S)) ≤ 4 * ((U * U) * (S * S)) :=
      Int.mul_le_mul_of_nonneg_left hkey (by omega)
    rw [Int.mul_assoc] at hmul
    rw [← Int.mul_assoc 4 (U * U) (S * S)] at h4
    exact Int.le_trans hmul h4
  · have hnonpos : (12 * (D * D) - P * P) * (U * U - S * S) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have hnonneg : 0 ≤ 4 * (U * U) * (S * S) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (int_sq_nonneg U)) (int_sq_nonneg S)
    exact Int.le_trans hnonpos hnonneg
