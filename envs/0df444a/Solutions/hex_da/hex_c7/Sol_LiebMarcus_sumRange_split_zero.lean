-- Prove2me | solution 1 for LiebMarcus.sumRange_split_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:42:06.007962+00:00
-- url     : https://prove2.me/submissions/20f0d8ba-69bd-44cc-8a6b-cf0c9daa95f1

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_ae.hex_4a.Thm_LiebMarcus_sumRange_succ

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (m : Nat) (g : Nat → Nat) :
    sumRange g (m + 1) = g 0 + sumRange (fun k => g (k + 1)) m := by
  induction m with
  | zero => simp [sumRange]
  | succ r ihr =>
    rw [sumRange_succ g (r + 1), sumRange_succ (fun k => g (k + 1)) r, ihr]
    omega
