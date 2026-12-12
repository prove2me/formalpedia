-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:57:42.42236+00:00
-- url     : https://prove2.me/submissions/f7e2f6ec-1db4-49ea-b7f1-72ead4f13855

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution {a : Int} (h : 0 ≤ a) : ∀ k : Nat, 0 ≤ a ^ k
  | 0 => by rw [Int.pow_zero]; decide
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (solution h k) h
