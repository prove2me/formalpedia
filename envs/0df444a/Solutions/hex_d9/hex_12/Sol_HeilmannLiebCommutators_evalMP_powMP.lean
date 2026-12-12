-- Prove2me | solution 1 for HeilmannLiebCommutators.evalMP_powMP
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:07:20.552827+00:00
-- url     : https://prove2.me/submissions/04520b08-f9c4-4655-b355-5a63d0fe49e0

import Definitions.hex_15.hex_74.Def_HeilmannLiebCommutators_991A0V
import Theorems.hex_cc.hex_fc.Thm_HeilmannLiebCommutators_evalMP_mulMP

open HeilmannLiebCommutators

theorem solution (env : Nat → Int) (p : List (Int × List Nat)) (n : Nat) :
    evalMP env (powMP p n) = (evalMP env p) ^ n := by
  induction n with
  | zero => simp [powMP, evalMP, evalMon]
  | succ k ih => simp [powMP, evalMP_mulMP, ih, Int.pow_succ]
