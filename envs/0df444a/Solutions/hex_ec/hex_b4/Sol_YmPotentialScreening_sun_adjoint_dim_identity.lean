-- Prove2me | solution 1 for YmPotentialScreening.sun_adjoint_dim_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:32:21.816379+00:00
-- url     : https://prove2.me/submissions/08db7ee8-edd8-4a0b-97f4-11fcebe28e0e

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9
import Theorems.hex_d1.hex_6f.Thm_YmPotentialScreening_add_assoc_pure
import Theorems.hex_f9.hex_a7.Thm_YmPotentialScreening_add_mul_pure
import Theorems.hex_f5.hex_7e.Thm_YmPotentialScreening_mul_add_pure
import Theorems.hex_5e.hex_94.Thm_YmPotentialScreening_mul_comm_pure

open YmPotentialScreening

theorem solution (k : Nat) :
    (k + 2) * (k + 2) = (k * k + 4 * k + 3) + 1 := by
  rw [add_mul_pure k 2 (k + 2), mul_add_pure k k 2, mul_add_pure 2 k 2]
  have h1 : k * 2 + 2 * k = 4 * k := by
    rw [mul_comm_pure k 2, ← add_mul_pure 2 2 k]
  rw [add_assoc_pure (k * k) (k * 2) (2 * k + 4)]
  rw [← add_assoc_pure (k * 2) (2 * k) 4, h1, ← add_assoc_pure (k * k) (4 * k) 4]
