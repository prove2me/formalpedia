-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.int_pow_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:22:35.532255+00:00
-- url     : https://prove2.me/submissions/469b5bed-bcdb-4824-acab-bef1502eeb72

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5
import Theorems.hex_53.hex_a3.Thm_PEnergyVectorChromaticSharp_int_pow_nonneg

open PEnergyVectorChromaticSharp

theorem solution {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ n : Nat, x ^ n ≤ y ^ n
  | 0 => by rw [Int.pow_zero, Int.pow_zero]; exact Int.le_refl 1
  | n + 1 => by
      rw [Int.pow_succ, Int.pow_succ]
      have h1 := Int.mul_le_mul_of_nonneg_right (solution hx hxy n) hx
      have h2 := Int.mul_le_mul_of_nonneg_left hxy (int_pow_nonneg y (Int.le_trans hx hxy) n)
      exact Int.le_trans h1 h2
