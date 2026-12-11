-- Prove2me | solution 1 for RechtReSharp.cheb_even_minus_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:41:08.978309+00:00
-- url     : https://prove2.me/submissions/47569c35-6431-4b48-a4ee-adb54edd0d70

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD
import Theorems.hex_ff.hex_a1.Thm_RechtReSharp_cheb_double_coupled
import Theorems.hex_92.hex_59.Thm_RechtReSharp_cheb_pell

open RechtReSharp

theorem solution (r : Nat) (x : Int) :
    1 - chebT (2 * (r + 1)) x = 2 * (1 - x * x) * chebU r x * chebU r x := by
  have h1 := (cheb_double_coupled (r + 1) x).1
  have h2 := cheb_pell r x
  grind
