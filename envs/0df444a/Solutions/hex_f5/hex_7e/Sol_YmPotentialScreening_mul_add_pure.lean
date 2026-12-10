-- Prove2me | solution 1 for YmPotentialScreening.mul_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:31:09.898636+00:00
-- url     : https://prove2.me/submissions/fb4e1687-49c1-463b-a042-d08bf5813e5d

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9
import Theorems.hex_f9.hex_a7.Thm_YmPotentialScreening_add_mul_pure
import Theorems.hex_5e.hex_94.Thm_YmPotentialScreening_mul_comm_pure

open YmPotentialScreening

theorem solution (a b c : Nat) : a * (b + c) = a * b + a * c := by
  rw [mul_comm_pure a (b + c), add_mul_pure, mul_comm_pure b a, mul_comm_pure c a]
