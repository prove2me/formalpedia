-- Prove2me | solution 2 for AllRLorentzKKTHamming.m8_bar_quartic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:49:19.239653+00:00
-- url     : https://prove2.me/submissions/03ab8130-959b-4760-9581-3adcd2286886

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT
import Theorems.hex_55.hex_44.Thm_AllRLorentzKKTHamming_int_add_sq
import Theorems.hex_7f.hex_d8.Thm_AllRLorentzKKTHamming_int_mul4

open AllRLorentzKKTHamming

theorem solution (x s : Int) (hs : s * s = 2) :
    (x * x + 2 * s * x + s) * (x * x - 2 * s * x - s) =
      x * x * x * x - 8 * (x * x) - 8 * x - 2 := by
  have h1 : (x * x + (2 * s * x + s)) * (x * x - (2 * s * x + s)) =
            (x * x) * (x * x) - (2 * s * x + s) * (2 * s * x + s) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (2 * s * x + s) (x * x)]
    omega
  have h2 : (2 * s * x + s) * (2 * s * x + s) = 8 * (x * x) + 8 * x + 2 := by
    rw [int_add_sq]
    have a : (2 * s * x) * (2 * s * x) = 4 * (s * s) * (x * x) := by
      have t1 : (2 * s * x) * (2 * s * x) = ((2 * s) * (2 * s)) * (x * x) := int_mul4 (2 * s) x (2 * s) x
      have t2 : (2 * s) * (2 * s) = 4 * (s * s) := by rw [int_mul4 2 s 2 s]; omega
      rw [t1, t2]
    have b : 2 * ((2 * s * x) * s) = 4 * (s * s) * x := by
      have t1 : (2 * s * x) * s = (2 * (s * s)) * x := by
        rw [Int.mul_right_comm (2 * s) x s, Int.mul_assoc 2 s s]
      rw [t1, hs]; omega
    rw [a, b, hs]
    omega
  have h3 : (x * x) * (x * x) = x * x * x * x := by
    rw [Int.mul_assoc (x * x) x x]
  have h4 : x * x + 2 * s * x + s = x * x + (2 * s * x + s) := by omega
  have h5 : x * x - 2 * s * x - s = x * x - (2 * s * x + s) := by omega
  rw [h4, h5, h1, h2, h3]
  omega
