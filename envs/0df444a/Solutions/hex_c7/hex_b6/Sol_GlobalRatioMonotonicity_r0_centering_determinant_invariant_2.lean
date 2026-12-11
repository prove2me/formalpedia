-- Prove2me | solution 2 for GlobalRatioMonotonicity.r0_centering_determinant_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:37:26.537905+00:00
-- url     : https://prove2.me/submissions/1eb680f6-88c0-4b33-affb-29372f852b6c

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (kd kf hdd hdf r0 : Rat) :
    kd * (hdf - r0 * kf) - kf * (hdd - r0 * kd) = kd * hdf - kf * hdd := by
  grind
