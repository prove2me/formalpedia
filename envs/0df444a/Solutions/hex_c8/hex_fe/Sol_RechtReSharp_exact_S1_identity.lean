-- Prove2me | solution 1 for RechtReSharp.exact_S1_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:43:14.16551+00:00
-- url     : https://prove2.me/submissions/7f535929-758a-4839-91a2-1490e9ba81f3

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD
import Theorems.hex_b2.hex_77.Thm_RechtReSharp_sum_j2_closed
import Theorems.hex_ad.hex_04.Thm_RechtReSharp_sum_j_closed

open RechtReSharp

theorem solution (k : Nat) (n : Int) :
    6 * B1 k n = (k : Int) * ((k : Int) - 1) * (3 * n - 2 * (k : Int) + 1) := by
  unfold B1
  have h1 := sum_j_closed k
  have h2 := sum_j2_closed k
  grind
