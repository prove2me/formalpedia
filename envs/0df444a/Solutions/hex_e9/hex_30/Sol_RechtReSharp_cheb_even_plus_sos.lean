-- Prove2me | solution 1 for RechtReSharp.cheb_even_plus_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:40:52.018217+00:00
-- url     : https://prove2.me/submissions/6a3d53f0-70ff-41ba-8d26-90c311b3010d

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD
import Theorems.hex_ff.hex_a1.Thm_RechtReSharp_cheb_double_coupled

open RechtReSharp

theorem solution (r : Nat) (x : Int) :
    1 + chebT (2 * r) x = 2 * chebT r x * chebT r x := by
  have h := (cheb_double_coupled r x).1
  omega
