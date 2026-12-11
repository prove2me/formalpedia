-- Prove2me | solution 2 for WignerMomentMagic.T13_reverse_monotonicity_B4_ge_B6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:44:25.523967+00:00
-- url     : https://prove2.me/submissions/002d4d5b-8e38-4f30-9f3d-8c47f565d93f

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Theorems.hex_16.hex_89.Thm_WignerMomentMagic_T08_cauchy_schwarz_finite_list

open WignerMomentMagic

theorem solution (xs : List Int) :
    sumPow 4 xs * sumPow 4 xs ≤ sumPow 2 xs * sumPow 6 xs := by
  have hd : ∀ ys : List Int, dotProd ys (ys.map (fun x => x * x * x)) = sumPow 4 ys := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      simp only [List.map_cons, dotProd, sumPow, ipowInt, Int.mul_one]
      rw [ih, Int.mul_assoc x x x]
  have ha : ∀ ys : List Int, sumSq ys = sumPow 2 ys := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x ys ih => simp only [sumSq, sumPow, ipowInt, Int.mul_one]; rw [ih]
  have hb : ∀ ys : List Int, sumSq (ys.map (fun x => x * x * x)) = sumPow 6 ys := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      simp only [List.map_cons, sumSq, sumPow, ipowInt, Int.mul_one]
      rw [ih]
      have h6 : x * x * x * (x * x * x) = x * (x * (x * (x * (x * x)))) := by
        rw [Int.mul_assoc x x x, Int.mul_assoc x (x * x) (x * (x * x)), Int.mul_assoc x x (x * (x * x))]
      rw [h6]
  have hlen : xs.length = (xs.map (fun x => x * x * x)).length := by simp
  have hcs := T08_cauchy_schwarz_finite_list xs (xs.map (fun x => x * x * x)) hlen
  rw [hd xs, ha xs, hb xs] at hcs
  exact hcs
