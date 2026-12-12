-- Prove2me | solution 2 for WalshScramble.central_binom_eq_twice_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:38:51.35865+00:00
-- url     : https://prove2.me/submissions/a5e38d98-c415-4b39-8e86-3788670e659d

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_81.hex_cc.Thm_WalshScramble_binom_symm

open WalshScramble

theorem solution (m : Nat) :
    binom (2 * m + 2) (m + 1) = 2 * binom (2 * m + 1) m := by
  have h2 : binom (2 * m + 1) (m + 1) = binom (2 * m + 1) m := by
    have hs := binom_symm (2 * m + 1) (m + 1) (by omega)
    have hsub : 2 * m + 1 - (m + 1) = m := by omega
    rw [hsub] at hs
    exact hs
  have hdef : binom (2 * m + 2) (m + 1) = binom (2 * m + 1) m + binom (2 * m + 1) (m + 1) := rfl
  rw [hdef, h2]
  omega
