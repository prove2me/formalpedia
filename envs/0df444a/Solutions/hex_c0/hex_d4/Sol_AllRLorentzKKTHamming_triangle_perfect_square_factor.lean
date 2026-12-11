-- Prove2me | solution 1 for AllRLorentzKKTHamming.triangle_perfect_square_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:44:08.881412+00:00
-- url     : https://prove2.me/submissions/6c5a28eb-407d-46b9-adf3-47b9849a7db6

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT
import Theorems.hex_55.hex_44.Thm_AllRLorentzKKTHamming_int_add_sq
import Theorems.hex_3f.hex_31.Thm_AllRLorentzKKTHamming_int_pow2_eq

open AllRLorentzKKTHamming

theorem solution (s0 : Int) :
    4 * (2 * s0 + 1) + (s0 ^ 2 - 4 * s0) = (s0 + 2) ^ 2 := by
  rw [int_pow2_eq s0, int_pow2_eq (s0 + 2), int_add_sq]
  omega
