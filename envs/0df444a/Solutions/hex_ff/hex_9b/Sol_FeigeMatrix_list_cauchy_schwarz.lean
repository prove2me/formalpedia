-- Prove2me | solution 1 for FeigeMatrix.list_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:24:45.065501+00:00
-- url     : https://prove2.me/submissions/6db94888-d7a3-4016-93dd-c462b1cfa6b3

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN
import Theorems.hex_88.hex_62.Thm_FeigeMatrix_int_sq_nonneg

open FeigeMatrix

theorem solution (xs : List Int) :
    sumInt xs * sumInt xs <= (xs.length : Int) * sumSqInt xs := by
  induction xs with
  | nil => simp [sumInt, sumSqInt]
  | cons x xs ih =>
    have hlen : ((x :: xs).length : Int) = 1 + (xs.length : Int) := by
      simp [Int.add_comm]
    have hdiff : ∀ (a : Int) (ys : List Int),
        0 <= (ys.length : Int) * (a * a) - 2 * (a * sumInt ys) + sumSqInt ys := by
      intro a ys
      induction ys with
      | nil => simp [sumInt, sumSqInt]
      | cons y ys ihy =>
        have hsq : 0 <= (a - y) * (a - y) := int_sq_nonneg (a - y)
        have hexp : (a - y) * (a - y) = a * a - 2 * (a * y) + y * y := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have hcomm : y * a = a * y := Int.mul_comm y a
          omega
        have hlen_y : ((y :: ys).length : Int) = 1 + (ys.length : Int) := by
          simp [Int.add_comm]
        simp only [sumInt, sumSqInt, hlen_y]
        rw [Int.add_mul 1 (ys.length : Int), Int.one_mul, Int.mul_add a y (sumInt ys), Int.mul_add 2]
        omega
    have haux := hdiff x xs
    simp only [sumInt, sumSqInt, hlen]
    have h1 : (x + sumInt xs) * (x + sumInt xs) =
        x * x + 2 * (x * sumInt xs) + sumInt xs * sumInt xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hcomm : sumInt xs * x = x * sumInt xs := Int.mul_comm (sumInt xs) x
      omega
    have h2 : (1 + (xs.length : Int)) * (x * x + sumSqInt xs) =
        x * x + sumSqInt xs + (xs.length : Int) * (x * x) + (xs.length : Int) * sumSqInt xs := by
      rw [Int.add_mul 1 (xs.length : Int), Int.one_mul, Int.mul_add (xs.length : Int)]
      omega
    rw [h1, h2]
    omega
