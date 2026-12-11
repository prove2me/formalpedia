-- Prove2me | solution 1 for CondExpCurvatureJump.single_and_mix_decompositions
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:28:35.679454+00:00
-- url     : https://prove2.me/submissions/b0eb08fc-50d5-4022-8101-17b21b53a2a2

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (R : Int) :
    (3 + R = (1 + R) + 2) ∧ (1 - R = -(1 + R) + 2) := by
  constructor <;> omega
