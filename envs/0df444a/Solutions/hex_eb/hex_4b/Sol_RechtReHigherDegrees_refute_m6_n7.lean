-- Prove2me | solution 1 for RechtReHigherDegrees.refute_m6_n7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:28:40.200119+00:00
-- url     : https://prove2.me/submissions/8011a0d7-bbd5-43ed-b009-7e586bd7f248

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    validFamily 7 9 4 ∧
    transferDen 6 7 4 > 0 ∧
    transferNum 6 7 9 4 < -transferDen 6 7 4 := by
  refine ⟨by unfold validFamily; decide, by decide, by decide⟩
