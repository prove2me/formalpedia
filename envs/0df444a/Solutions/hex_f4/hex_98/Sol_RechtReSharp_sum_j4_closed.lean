-- Prove2me | solution 1 for RechtReSharp.sum_j4_closed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:40:04.223012+00:00
-- url     : https://prove2.me/submissions/6914d1b4-6859-4ce9-a0cd-0d9a1fd93cbd

import Mathlib
import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (k : Nat) :
    30 * powSum 4 k =
      ((k : Int) - 1) * (k : Int) * (2 * (k : Int) - 1) *
      (3 * (k : Int) * (k : Int) - 3 * (k : Int) - 1) := by
  induction k with
  | zero => simp [powSum]
  | succ n ih => simp only [powSum]; push_cast; nlinarith [ih]
