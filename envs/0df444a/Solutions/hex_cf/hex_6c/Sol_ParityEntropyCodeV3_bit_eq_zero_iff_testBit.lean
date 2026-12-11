-- Prove2me | solution 1 for ParityEntropyCodeV3.bit_eq_zero_iff_testBit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:56:53.317797+00:00
-- url     : https://prove2.me/submissions/fe7792fd-ea0a-4992-bd23-842a1abbe025

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (x j : Nat) :
    (x >>> j) % 2 = 0 ↔ x.testBit j = false := by
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  constructor
  · intro h; simp [h]
  · intro h; have : ¬ (x / 2 ^ j % 2 = 1) := by simpa using h
    omega
