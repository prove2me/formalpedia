-- Prove2me | solution 1 for QuantumKineticProofreading.T31_chiral_triangle_sub_f5_suppression
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:04:40.784958+00:00
-- url     : https://prove2.me/submissions/60350fea-06e6-4109-afc5-698a87086781

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading
theorem solution (p q : Int) (hq : p < q) :
    q * q < 3 * (p * p) - 6 * (p * q) + 4 * (q * q) := by
  have h := Int.mul_pos (show 0 < q - p by omega) (show 0 < q - p by omega)
  grind
