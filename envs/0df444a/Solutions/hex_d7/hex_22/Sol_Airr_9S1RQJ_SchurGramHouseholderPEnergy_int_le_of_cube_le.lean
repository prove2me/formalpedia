-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.int_le_of_cube_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:58:43.808344+00:00
-- url     : https://prove2.me/submissions/54a37a43-0bfb-471e-953b-b9114e2531dc

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ
import Theorems.hex_ea.hex_02.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_int_pow_mono_le

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution {a b : Int} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  rcases Int.le_total a b with hab | hba
  · exact hab
  · by_cases hlt : b < a
    · exfalso
      have hba1 : b + 1 ≤ a := hlt
      have hb2 : 0 ≤ b * b := Int.mul_nonneg hb hb
      have hdiff : (b + 1) ^ 3 - b ^ 3 = 3 * (b * b) + 3 * b + 1 := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_one]
        omega
      have hle : (b + 1) ^ 3 ≤ a ^ 3 := int_pow_mono_le (by omega) hba1 3
      omega
    · omega
