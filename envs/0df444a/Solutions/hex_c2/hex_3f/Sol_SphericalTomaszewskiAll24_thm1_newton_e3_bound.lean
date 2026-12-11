-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm1_newton_e3_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:48:53.582035+00:00
-- url     : https://prove2.me/submissions/5d1faabb-685d-431f-a46e-39b72ef9a301

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
import Theorems.hex_c9.hex_9b.Thm_SphericalTomaszewskiAll24_sq_nonneg_int
import Theorems.hex_44.hex_d8.Thm_SphericalTomaszewskiAll24_sum_list_nonneg
import Theorems.hex_a2.hex_02.Thm_SphericalTomaszewskiAll24_thm1_newton_e2_bound

open SphericalTomaszewskiAll24

theorem solution : ∀ (xs : List Int), (∀ x ∈ xs, 0 ≤ x) →
    3 * elemSym3 xs ≤ xs.sum * elemSym2 xs
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (List.Mem.head xs)
    have hxs_all : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (List.Mem.tail x hy)
    have ih := solution xs hxs_all
    have he2_ub := thm1_newton_e2_bound xs
    have hsum_nn := sum_list_nonneg xs hxs_all
    change 3 * (x * elemSym2 xs + elemSym3 xs) ≤ (x + xs.sum) * (x * xs.sum + elemSym2 xs)
    have h1 : x * (2 * elemSym2 xs) ≤ x * (xs.sum * xs.sum) := Int.mul_le_mul_of_nonneg_left he2_ub hx
    have h2 : 0 ≤ x * x * xs.sum := Int.mul_nonneg (sq_nonneg_int x) hsum_nn
    have hexp : (x + xs.sum) * (x * xs.sum + elemSym2 xs) =
        x * x * xs.sum + x * elemSym2 xs + x * (xs.sum * xs.sum) + xs.sum * elemSym2 xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have ha1 : x * (x * xs.sum) = x * x * xs.sum := (Int.mul_assoc x x xs.sum).symm
      have ha2 : xs.sum * (x * xs.sum) = x * (xs.sum * xs.sum) := by
        rw [← Int.mul_assoc, Int.mul_comm xs.sum x, Int.mul_assoc]
      rw [ha1, ha2]
      omega
    rw [hexp]
    have h3 : x * (2 * elemSym2 xs) = 2 * (x * elemSym2 xs) := by
      rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
    omega
