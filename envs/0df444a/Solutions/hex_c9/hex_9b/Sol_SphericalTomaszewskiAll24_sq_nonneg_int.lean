-- Prove2me | solution 1 for SphericalTomaszewskiAll24.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:46:33.755272+00:00
-- url     : https://prove2.me/submissions/8469e958-0280-43fb-99c9-a833f8d42726

import Mathlib
import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
open SphericalTomaszewskiAll24
theorem solution (x : Int) : 0 ≤ x * x := mul_self_nonneg x
