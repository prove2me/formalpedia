-- Prove2me | solution 1 for GlobalRatioMonotonicity.r0_centering_determinant_invariant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:26:54.548201+00:00
-- url     : https://prove2.me/submissions/ec90e7f3-1b7b-4604-80d9-42227bf99671

import Mathlib.Tactic.Ring
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (kd kf hdd hdf r0 : Rat) :
    kd * (hdf - r0 * kf) - kf * (hdd - r0 * kd) = kd * hdf - kf * hdd := by ring
