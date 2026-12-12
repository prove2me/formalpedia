-- Prove2me | solution 2 for OV82.sumRangeNat_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:41:40.456185+00:00
-- url     : https://prove2.me/submissions/e02db1ae-7990-4503-98b4-0f598f2f4d62

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (m : Nat) : sumRangeNat (fun _ => 0) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumRangeNat, ih]
