-- Prove2me | solution 1 for CoadjointFlagSync.real_flag_c5_mode_pi5_trace_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:52:11.786256+00:00
-- url     : https://prove2.me/submissions/f5dcaa07-c9fa-402b-8968-3bdd1f8ac15a

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D g : Int) (hD : 0 < D) (hg : 0 ≤ g) :
    0 ≤ g * (D + g) ∧ (5 : Int) * 1 * 1 < 5 * 5 := by
  refine ⟨by positivity, by norm_num⟩
