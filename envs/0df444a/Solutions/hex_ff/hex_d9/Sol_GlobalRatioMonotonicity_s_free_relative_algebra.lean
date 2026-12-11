-- Prove2me | solution 1 for GlobalRatioMonotonicity.s_free_relative_algebra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:26:59.486369+00:00
-- url     : https://prove2.me/submissions/d9d724f4-a411-4385-bd80-51e3252a172f

import Mathlib.Tactic.Ring
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (S beta mD mN mPhi JN JD : Rat) :
    let Eprime_num := (-S / 2) * (mD * mPhi + 8 * beta * beta * beta * (mD * JN - mN * JD))
    let Q_num := mD * mPhi
    let Xfull_num := 8 * beta * beta * beta * (mD * JN - mN * JD)
    Eprime_num = (-S / 2) * (Q_num + Xfull_num) := by
  intro Eprime_num Q_num Xfull_num
  simp only [Eprime_num, Q_num, Xfull_num]
