-- Prove2me | solution 2 for GlobalRatioMonotonicity.s_free_relative_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:35:44.915987+00:00
-- url     : https://prove2.me/submissions/b63977b7-8c5c-4c46-9d42-aa4b6b326c8f

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (S beta mD mN mPhi JN JD : Rat) :
    let Eprime_num := (-S / 2) * (mD * mPhi + 8 * beta * beta * beta * (mD * JN - mN * JD))
    let Q_num := mD * mPhi
    let Xfull_num := 8 * beta * beta * beta * (mD * JN - mN * JD)
    Eprime_num = (-S / 2) * (Q_num + Xfull_num) := by
  grind
