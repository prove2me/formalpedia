-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:55:47.694639+00:00
-- url     : https://prove2.me/submissions/d07372d7-5a1a-4a55-8c81-1ebf21a45b52

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_89.hex_d9.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sumRangeInt_add
import Theorems.hex_64.hex_ff.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sumRangeInt_zero

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (f : Nat → Nat → Int) (m n : Nat) :
    sumRangeInt (fun i => sumRangeInt (fun j => f i j) n) m =
    sumRangeInt (fun j => sumRangeInt (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [sumRangeInt]
    exact (sumRangeInt_zero n).symm
  | succ m ihm =>
    simp only [sumRangeInt]
    rw [ihm, ← sumRangeInt_add]
