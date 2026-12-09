-- Prove2me | solution 1 for OpenAISunflowersSharpExt.trapezoid_quadratic_semiperimeter_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:02:22.482854+00:00
-- url     : https://prove2.me/submissions/2abed121-0e41-4f82-9efc-36fdcc21acfd

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_c5.hex_bc.Thm_OpenAISunflowersSharpExt_mul_sq_eq
import Theorems.hex_42.hex_6d.Thm_OpenAISunflowersSharpExt_sq_add_int
import Theorems.hex_91.hex_9e.Thm_OpenAISunflowersSharpExt_sq_nonneg_int

open OpenAISunflowersSharpExt

theorem solution (s u D : Int)
    (hD : 0 < D) (hu : D ≤ 4 * u) :
    (D * D) * (s * s + u * u) ≤ (D * u + 2 * (s * s)) * (D * u + 2 * (s * s)) ∧
    ((3 : Int) * 5 - 8 = 7) := by
  refine ⟨?_, rfl⟩
  have hdiff :
      (D * u + 2 * (s * s)) * (D * u + 2 * (s * s)) - (D * D) * (s * s + u * u)
      = (s * s) * (D * (4 * u - D) + 4 * (s * s)) := by
    rw [sq_add_int (D * u) (2 * (s * s)), mul_sq_eq D u,
        mul_sq_eq 2 (s * s), Int.mul_add (D * D) (s * s) (u * u),
        Int.mul_add (s * s), Int.mul_sub D (4 * u) D]
    have t1 : 2 * (D * u * (2 * (s * s))) = (s * s) * (D * (4 * u)) := by
      have h1 : 2 * (D * u * (2 * (s * s))) = (s * s) * (2 * 2 * (D * u)) := by ac_rfl
      have h4 : (2 : Int) * 2 * (D * u) = D * (4 * u) := by
        rw [← Int.mul_assoc, Int.mul_comm ((2 : Int) * 2) D, Int.mul_assoc]; rfl
      rw [h1, h4]
    have t2 : (s * s) * (D * D) = (D * D) * (s * s) := Int.mul_comm _ _
    have t3 : (2 : Int) * 2 * ((s * s) * (s * s)) = (s * s) * (4 * (s * s)) := by
      rw [← Int.mul_assoc, Int.mul_comm ((2 : Int) * 2) (s * s), Int.mul_assoc]; rfl
    rw [Int.mul_sub (s * s), t1, t2, t3]; omega
  have hnn : 0 ≤ (s * s) * (D * (4 * u - D) + 4 * (s * s)) :=
    Int.mul_nonneg (sq_nonneg_int s)
      (Int.add_nonneg (Int.mul_nonneg (by omega) (by omega))
        (Int.mul_nonneg (by omega) (sq_nonneg_int s)))
  omega
