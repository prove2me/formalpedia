-- Prove2me | solution 2 for WalshScramble.central_binom_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:39:08.263853+00:00
-- url     : https://prove2.me/submissions/6cfb87c6-5b92-4119-9dee-02c79d941d83

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_6f.hex_27.Thm_WalshScramble_binom_step
import Theorems.hex_81.hex_cc.Thm_WalshScramble_binom_symm
import Theorems.hex_ea.hex_e9.Thm_WalshScramble_central_binom_eq_twice_odd

open WalshScramble

theorem solution (m : Nat) :
    (m + 1) * binom (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * binom (2 * m) m := by
  have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [h1, central_binom_eq_twice_odd m]
  have h2 : binom (2 * m + 1) (m + 1) = binom (2 * m + 1) m := by
    have hs := binom_symm (2 * m + 1) (m + 1) (by omega)
    have hsub : 2 * m + 1 - (m + 1) = m := by omega
    rw [hsub] at hs
    exact hs
  have hstep := binom_step (2 * m) m
  calc (m + 1) * (2 * binom (2 * m + 1) m)
      = 2 * ((m + 1) * binom (2 * m + 1) m) := by rw [Nat.mul_left_comm]
    _ = 2 * ((m + 1) * binom (2 * m + 1) (m + 1)) := by rw [h2]
    _ = 2 * ((2 * m + 1) * binom (2 * m) m) := by rw [hstep]
    _ = 2 * (2 * m + 1) * binom (2 * m) m := by rw [Nat.mul_assoc]
