-- Prove2me | solution 2 for RechtReSharp.sum_j4_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:42:57.247394+00:00
-- url     : https://prove2.me/submissions/0257b280-6e59-4c25-b5a4-de4b5024af22

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (k : Nat) :
    30 * powSum 4 k =
      ((k : Int) - 1) * (k : Int) * (2 * (k : Int) - 1) *
      (3 * (k : Int) * (k : Int) - 3 * (k : Int) - 1) := by
  induction k with
  | zero => simp [powSum]
  | succ m ih =>
    simp only [powSum]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    have hp : ((m : Int) ^ 4) = (m : Int) * (m : Int) * (m : Int) * (m : Int) := by grind
    rw [hcast, hp]; grind
