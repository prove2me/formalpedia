-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.int_pow_mono_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:55:01.787669+00:00
-- url     : https://prove2.me/submissions/2a88582a-0987-43a3-ad22-8aa931ec4148

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF
import Theorems.hex_68.hex_d4.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_pow_nonneg

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by rw [Int.pow_zero, Int.pow_zero]; decide
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    have ih := solution ha hab k
    have hp : 0 ≤ a ^ k := int_pow_nonneg ha k
    have h1 : 0 ≤ (b ^ k - a ^ k) * a := Int.mul_nonneg (by omega) ha
    have h2 : 0 ≤ b ^ k * (b - a) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at h1
    rw [Int.mul_sub] at h2
    omega
