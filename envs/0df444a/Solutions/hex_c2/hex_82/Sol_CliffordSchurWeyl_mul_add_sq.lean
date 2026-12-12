-- Prove2me | solution 1 for CliffordSchurWeyl.mul_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:30:13.793509+00:00
-- url     : https://prove2.me/submissions/75f540a6-7b2c-479a-bc8f-11726c823911

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcomm : b * a = a * b := Int.mul_comm b a
  rw [hcomm]
  omega
