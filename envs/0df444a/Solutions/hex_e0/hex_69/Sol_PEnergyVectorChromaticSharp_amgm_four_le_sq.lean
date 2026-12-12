-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.amgm_four_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:26:58.075415+00:00
-- url     : https://prove2.me/submissions/e115ce43-aeb2-45f1-a4db-0ecc53ec9ab8

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_a5.hex_ce.Thm_PEnergyVectorChromaticSharp_int_sq_nonneg

open PEnergyVectorChromaticSharp

theorem solution (A B : Int) : 4 * (A * B) ≤ (A + B) * (A + B) := by
  have hnn : 0 ≤ (A - B) * (A - B) := int_sq_nonneg (A - B)
  have hexp : (A + B) * (A + B) - (A - B) * (A - B) = 4 * (A * B) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm B A]; omega
  omega
