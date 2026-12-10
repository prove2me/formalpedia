-- Prove2me | solution 1 for RechtReHigherDegrees.refute_m7_n7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:28:51.425514+00:00
-- url     : https://prove2.me/submissions/2bb26fdc-e115-418f-8e5a-d99be66ef021

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    validFamily 7 2 1 ∧
    transferDen 7 7 1 > 0 ∧
    transferNum 7 7 2 1 * 216 = transferDen 7 7 1 * (-337) ∧
    transferNum 7 7 2 1 < -transferDen 7 7 1 := by
  refine ⟨by unfold validFamily; decide, by decide, by decide, by decide⟩
