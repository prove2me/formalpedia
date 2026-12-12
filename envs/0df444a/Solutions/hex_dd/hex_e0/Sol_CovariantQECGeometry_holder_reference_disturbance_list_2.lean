-- Prove2me | solution 2 for CovariantQECGeometry.holder_reference_disturbance_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:59:08.398298+00:00
-- url     : https://prove2.me/submissions/a4196c42-1a44-4e9d-a25f-9134a6f8c27f

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
import Theorems.hex_03.hex_08.Thm_CovariantQECGeometry_int_mul_abs_bound

open CovariantQECGeometry

theorem solution (M : Int) :
    ∀ xs : List (Int × Int), allBoundedFst M xs →
      -(M * sumAbsSnd xs) ≤ sumProd xs ∧ sumProd xs ≤ M * sumAbsSnd xs
  | [], _ => by simp [sumProd, sumAbsSnd]
  | (a, b) :: xs, ⟨ha1, ha2, hrest⟩ => by
      have ih := solution M xs hrest
      have hterm := int_mul_abs_bound M a b ha1 ha2
      simp [sumProd, sumAbsSnd]
      have hdist : M * (intAbs b + sumAbsSnd xs) = M * intAbs b + M * sumAbsSnd xs := by grind
      omega
