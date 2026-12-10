-- Prove2me | solution 1 for RechtReHigherDegrees.refute_m8_n13
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:29:57.725788+00:00
-- url     : https://prove2.me/submissions/2bcb3db8-f9fa-45ad-a47c-88aa3f289762

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    validFamily 13 27 10 ∧
    transferDen 8 13 10 > 0 ∧
    transferNum 8 13 27 10 < -transferDen 8 13 10 := by
  refine ⟨by unfold validFamily; decide, by decide, by decide⟩
