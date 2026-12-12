-- Prove2me | solution 2 for OV82.binom_gt_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:39:38.570932+00:00
-- url     : https://prove2.me/submissions/9f814cc3-e330-44d5-b5b2-95db5bdc1047

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp [binom, ih k' (by omega), ih (k' + 1) (by omega)]
