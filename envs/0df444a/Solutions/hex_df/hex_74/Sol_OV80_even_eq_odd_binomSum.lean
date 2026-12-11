-- Prove2me | solution 1 for OV80.even_eq_odd_binomSum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:16:20.247552+00:00
-- url     : https://prove2.me/submissions/13ba834b-00b9-4a36-9054-c8ab87a19de5

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_8d.hex_b1.Thm_OV80_binom_gt_zero
import Theorems.hex_9d.hex_c0.Thm_OV80_even_odd_succ

open OV80

theorem solution (n : Nat) :
    evenBinomSumTo (n + 1) (n + 1) = oddBinomSumTo (n + 1) (n + 1) := by
  have h := even_odd_succ n n
  have he : evenBinomSumTo n (n + 1) = evenBinomSumTo n n := by
    simp [evenBinomSumTo, binom_gt_zero n (n + 1) (by omega)]
  have ho : oddBinomSumTo n (n + 1) = oddBinomSumTo n n := by
    simp [oddBinomSumTo, binom_gt_zero n (n + 1) (by omega)]
  rw [h.1, h.2, he, ho]
  omega
