-- Prove2me | solution 1 for CondExpCurvatureJump.variance_splitting_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:27:50.968014+00:00
-- url     : https://prove2.me/submissions/4f7010ac-71be-4fca-ae25-5ff6f6d37d96

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (p q s A B : Int) (hs : p + q = s) :
    s * (p * (A * A) + q * (B * B)) =
      (p * A + q * B) * (p * A + q * B) + p * q * ((A - B) * (A - B)) := by
  subst hs
  grind
