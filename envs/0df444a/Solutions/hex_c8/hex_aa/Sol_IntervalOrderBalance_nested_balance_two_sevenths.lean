-- Prove2me | solution 1 for IntervalOrderBalance.nested_balance_two_sevenths
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:24:56.48515+00:00
-- url     : https://prove2.me/submissions/9b779371-f688-419e-a63c-074b839bf66c

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (a0 Pm Pp Sm Sp : Int)
    (ha0 : 0 < a0)
    (hPm : a0 ≤ Pm)
    (hSm : a0 * Sm ≤ Pm * Pm)
    (htan3 : 6 * Pp ≤ 2 * Sp + 6 * a0)
    (hSp : Pp * (Pp + a0) ≤ 2 * a0 * Sp)
    (hgap : Sp - Sm ≤ Pp + Pm) :
    2 * (Pp + Pm) ≤ 7 * Pm := by
  by_cases hgt : 5 * Pm < 2 * Pp
  · by_cases hsmall : Pm ≤ 2 * a0
    · have hlin : 4 * Pp - 6 * a0 ≤ 2 * Sm + 2 * Pm := by omega
      have hmul : a0 * (4 * Pp - 6 * a0) ≤ a0 * (2 * Sm + 2 * Pm) :=
        Int.mul_le_mul_of_nonneg_left hlin (Int.le_of_lt ha0)
      have hgt_a : a0 * (10 * Pm) < a0 * (4 * Pp) :=
        Int.mul_lt_mul_of_pos_left (by omega) ha0
      have hfac : (Pm - a0) * (Pm - 3 * a0) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have e1 : a0 * (4 * Pp - 6 * a0) = a0 * (4 * Pp) - 6 * (a0 * a0) := by
        rw [Int.mul_sub]
        have : a0 * (6 * a0) = 6 * (a0 * a0) := by rw [← Int.mul_assoc, Int.mul_comm a0 6, Int.mul_assoc]
        omega
      have e2 : a0 * (2 * Sm + 2 * Pm) = 2 * (a0 * Sm) + 2 * (a0 * Pm) := by
        rw [Int.mul_add]
        have : a0 * (2 * Sm) = 2 * (a0 * Sm) := by rw [← Int.mul_assoc, Int.mul_comm a0 2, Int.mul_assoc]
        have : a0 * (2 * Pm) = 2 * (a0 * Pm) := by rw [← Int.mul_assoc, Int.mul_comm a0 2, Int.mul_assoc]
        omega
      have e3 : a0 * (10 * Pm) = 10 * (a0 * Pm) := by
        rw [← Int.mul_assoc, Int.mul_comm a0 10, Int.mul_assoc]
      have e4 : (Pm - a0) * (Pm - 3 * a0) = Pm * Pm - 4 * (a0 * Pm) + 3 * (a0 * a0) := by
        simp only [Int.sub_mul, Int.mul_sub]
        have c1 : Pm * (3 * a0) = 3 * (a0 * Pm) := by rw [← Int.mul_assoc, Int.mul_comm Pm 3, Int.mul_assoc, Int.mul_comm Pm a0]
        have c2 : a0 * (3 * a0) = 3 * (a0 * a0) := by rw [← Int.mul_assoc, Int.mul_comm a0 3, Int.mul_assoc]
        omega
      omega
    · have hgap_a : 8 * a0 * (Sp - Sm) ≤ 8 * a0 * (Pp + Pm) :=
        Int.mul_le_mul_of_nonneg_left hgap (by omega)
      have h4Sp : 4 * (Pp * (Pp + a0)) ≤ 4 * (2 * a0 * Sp) :=
        Int.mul_le_mul_of_nonneg_left hSp (by omega)
      have h8Sm : 8 * (a0 * Sm) ≤ 8 * (Pm * Pm) :=
        Int.mul_le_mul_of_nonneg_left hSm (by omega)
      have hquad_ub : 4 * (Pp * Pp) - 4 * (a0 * Pp) ≤ 8 * (Pm * Pm) + 8 * (a0 * Pm) := by
        have e1 : 8 * a0 * (Sp - Sm) = 4 * (2 * a0 * Sp) - 8 * (a0 * Sm) := by
          simp only [Int.mul_sub, Int.mul_assoc]
          omega
        have e2 : 8 * a0 * (Pp + Pm) = 8 * (a0 * Pp) + 8 * (a0 * Pm) := by
          rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
        have e3 : 4 * (Pp * (Pp + a0)) = 4 * (Pp * Pp) + 4 * (a0 * Pp) := by
          rw [Int.mul_add, Int.mul_add, Int.mul_comm Pp a0]
        omega
      have hprod_pos : 0 < (2 * Pp - 5 * Pm) * (2 * Pp + 5 * Pm - 2 * a0) :=
        Int.mul_pos (by omega) (by omega)
      have hdiff : (2 * Pp - 5 * Pm) * (2 * Pp + 5 * Pm - 2 * a0) =
          (4 * (Pp * Pp) - 4 * (a0 * Pp)) - (25 * (Pm * Pm) - 10 * (a0 * Pm)) := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
        have c1 : Pp * (2 * Pp) = 2 * (Pp * Pp) := by rw [← Int.mul_assoc, Int.mul_comm Pp 2, Int.mul_assoc]
        have c2 : Pp * (5 * Pm) = 5 * (Pm * Pp) := by rw [← Int.mul_assoc, Int.mul_comm Pp 5, Int.mul_assoc, Int.mul_comm Pp Pm]
        have c3 : Pm * (2 * Pp) = 2 * (Pm * Pp) := by rw [← Int.mul_assoc, Int.mul_comm Pm 2, Int.mul_assoc]
        have c4 : Pm * (5 * Pm) = 5 * (Pm * Pm) := by rw [← Int.mul_assoc, Int.mul_comm Pm 5, Int.mul_assoc]
        have c5 : Pp * (2 * a0) = 2 * (a0 * Pp) := by rw [← Int.mul_assoc, Int.mul_comm Pp 2, Int.mul_assoc, Int.mul_comm Pp a0]
        have c6 : Pm * (2 * a0) = 2 * (a0 * Pm) := by rw [← Int.mul_assoc, Int.mul_comm Pm 2, Int.mul_assoc, Int.mul_comm Pm a0]
        omega
      have hfac : 0 < Pm * (17 * Pm - 18 * a0) := Int.mul_pos (by omega) (by omega)
      have hfac_exp : Pm * (17 * Pm - 18 * a0) = 17 * (Pm * Pm) - 18 * (a0 * Pm) := by
        rw [Int.mul_sub]
        have e1 : Pm * (17 * Pm) = 17 * (Pm * Pm) := by rw [← Int.mul_assoc, Int.mul_comm Pm 17, Int.mul_assoc]
        have e2 : Pm * (18 * a0) = 18 * (a0 * Pm) := by rw [← Int.mul_assoc, Int.mul_comm Pm 18, Int.mul_assoc, Int.mul_comm Pm a0]
        omega
      omega
  · omega
