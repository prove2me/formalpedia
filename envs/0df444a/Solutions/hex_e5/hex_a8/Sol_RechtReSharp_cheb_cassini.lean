-- Prove2me | solution 1 for RechtReSharp.cheb_cassini
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:40:17.950352+00:00
-- url     : https://prove2.me/submissions/4ab387e4-1bd7-483d-ace3-508aeebf952f

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (r : Nat) (x : Int) :
    chebT (r + 1) x * chebT (r + 1) x + chebT r x * chebT r x
      - 2 * x * chebT (r + 1) x * chebT r x = 1 - x * x := by
  induction r with
  | zero => simp [chebT]; grind
  | succ k ih =>
    have hrec : chebT (k + 2) x = 2 * x * chebT (k + 1) x - chebT k x := rfl
    grind
