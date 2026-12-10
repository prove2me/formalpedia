-- Prove2me | solution 1 for RechtReHigherDegrees.refute_upper_m20_n20
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:30:14.37082+00:00
-- url     : https://prove2.me/submissions/523d69fd-fe57-4058-8b0e-40a55d58f5f0

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    validFamily 20 11 4 ∧
    transferDen 20 20 4 > 0 ∧
    transferNum 20 20 11 4 > transferDen 20 20 4 ∧
    transferNum 20 20 11 4 * 1000 > transferDen 20 20 4 * 1038 := by
  refine ⟨by unfold validFamily; decide, by decide, by decide, by decide⟩
