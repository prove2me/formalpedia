-- Prove2me | solution 2 for Airr_9TJVTH.ym222_universal_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:00:19.71562+00:00
-- url     : https://prove2.me/submissions/c4b8b366-c8f3-4666-a126-a9961785edbc

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH
import Theorems.hex_8e.hex_25.Thm_Airr_9TJVTH_add_comm_z
import Theorems.hex_b2.hex_78.Thm_Airr_9TJVTH_add_le_add_z
import Theorems.hex_b5.hex_f9.Thm_Airr_9TJVTH_add_mul_z
import Theorems.hex_8c.hex_7a.Thm_Airr_9TJVTH_pair_sum_bound
import Theorems.hex_e5.hex_1b.Thm_Airr_9TJVTH_two_mul_z

open Airr_9TJVTH

theorem solution (xs : List Nat) :
    sumList xs * sumList xs ≤ xs.length * sumSq xs := by
  induction xs with
  | nil => exact Nat.le.refl
  | cons a rest ih =>
    have hpair := pair_sum_bound a rest
    have hlhs : (a + sumList rest) * (a + sumList rest)
              = a * a + 2 * (a * sumList rest) + sumList rest * sumList rest := by
      calc
        (a + sumList rest) * (a + sumList rest)
            = (a + sumList rest) * a + (a + sumList rest) * sumList rest := Nat.mul_add _ _ _
        _ = (a * a + sumList rest * a) + (a * sumList rest + sumList rest * sumList rest) := by
            rw [add_mul_z, add_mul_z]
        _ = (a * a + a * sumList rest) + (a * sumList rest + sumList rest * sumList rest) := by
            rw [Nat.mul_comm (sumList rest) a]
        _ = a * a + (a * sumList rest + (a * sumList rest + sumList rest * sumList rest)) := Nat.add_assoc _ _ _
        _ = a * a + ((a * sumList rest + a * sumList rest) + sumList rest * sumList rest) :=
            congrArg (a * a + ·) (Nat.add_assoc _ _ _).symm
        _ = a * a + (2 * (a * sumList rest) + sumList rest * sumList rest) := by
            rw [(two_mul_z (a * sumList rest)).symm]
        _ = a * a + 2 * (a * sumList rest) + sumList rest * sumList rest := (Nat.add_assoc _ _ _).symm
    have hrhs : (rest.length + 1) * (a * a + sumSq rest)
              = a * a + (rest.length * (a * a) + sumSq rest) + rest.length * sumSq rest := by
      calc
        (rest.length + 1) * (a * a + sumSq rest)
            = rest.length * (a * a + sumSq rest) + 1 * (a * a + sumSq rest) := add_mul_z _ _ _
        _ = (rest.length * (a * a) + rest.length * sumSq rest) + (a * a + sumSq rest) := by
            rw [Nat.mul_add, Nat.one_mul]
        _ = (a * a + sumSq rest) + (rest.length * (a * a) + rest.length * sumSq rest) := add_comm_z _ _
        _ = a * a + (sumSq rest + (rest.length * (a * a) + rest.length * sumSq rest)) := Nat.add_assoc _ _ _
        _ = a * a + ((sumSq rest + rest.length * (a * a)) + rest.length * sumSq rest) :=
            congrArg (a * a + ·) (Nat.add_assoc _ _ _).symm
        _ = a * a + ((rest.length * (a * a) + sumSq rest) + rest.length * sumSq rest) :=
            congrArg (fun t => a * a + (t + rest.length * sumSq rest)) (add_comm_z _ _)
        _ = a * a + (rest.length * (a * a) + sumSq rest) + rest.length * sumSq rest :=
            (Nat.add_assoc _ _ _).symm
    have hstep1 : a * a + 2 * (a * sumList rest) ≤ a * a + (rest.length * (a * a) + sumSq rest) :=
      add_le_add_z Nat.le.refl hpair
    have hstep2 := add_le_add_z hstep1 ih
    exact hlhs.symm ▸ hrhs.symm ▸ hstep2
