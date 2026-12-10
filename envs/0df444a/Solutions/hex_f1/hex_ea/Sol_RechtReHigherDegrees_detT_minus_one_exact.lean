-- Prove2me | solution 1 for RechtReHigherDegrees.detT_minus_one_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:28:43.657988+00:00
-- url     : https://prove2.me/submissions/ccb0fb50-7fb0-41a8-b544-1d233d9105e3

import Mathlib
import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (n lam : Int) :
    detTNum n lam - detTDen n = (3 - lam) * n - 2 := by
  unfold detTNum detTDen; ring
