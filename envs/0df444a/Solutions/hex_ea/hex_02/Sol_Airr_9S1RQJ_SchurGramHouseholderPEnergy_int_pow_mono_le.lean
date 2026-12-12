-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.int_pow_mono_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:57:59.071849+00:00
-- url     : https://prove2.me/submissions/73899a79-41d3-4ed5-8cf1-f0caa757c6ca

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ
import Theorems.hex_d9.hex_a3.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_int_pow_nonneg

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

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
