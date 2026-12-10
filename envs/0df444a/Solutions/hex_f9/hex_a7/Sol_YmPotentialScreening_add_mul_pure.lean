-- Prove2me | solution 1 for YmPotentialScreening.add_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:30:53.249943+00:00
-- url     : https://prove2.me/submissions/e85f629e-008d-45f1-b710-54c87ff7b7af

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9
import Theorems.hex_d1.hex_6f.Thm_YmPotentialScreening_add_assoc_pure
import Theorems.hex_69.hex_46.Thm_YmPotentialScreening_add_comm_pure

open YmPotentialScreening

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + b) * k + (a + b) = (a * k + a) + (b * k + b)
    rw [ih]
    rw [add_assoc_pure (a * k) (b * k) (a + b)]
    rw [← add_assoc_pure (b * k) a b]
    rw [add_comm_pure (b * k) a]
    rw [add_assoc_pure a (b * k) b]
    rw [← add_assoc_pure (a * k) a (b * k + b)]
