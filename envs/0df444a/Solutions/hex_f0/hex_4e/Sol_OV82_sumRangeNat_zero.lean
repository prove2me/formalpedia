-- Prove2me | solution 1 for OV82.sumRangeNat_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:40:20.086904+00:00
-- url     : https://prove2.me/submissions/b0d777cd-89c3-4fe3-8622-fa7ebc454540

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (m : Nat) : sumRangeNat (fun _ => 0) m = 0 := by
  induction m with
  | zero => simp [sumRangeNat]
  | succ m ih => simp only [sumRangeNat, ih]
