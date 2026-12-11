-- Prove2me | solution 2 for CondExpCurvatureJump.popa_exact_specializations
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:31:30.36519+00:00
-- url     : https://prove2.me/submissions/2592247f-f381-43a1-bee4-4b46318b53c7

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution :
    (3 + 2 : Int) * 12 = 5 * (4 * 3) ∧
    (4 + 2 : Int) * 8 = 3 * (4 * 4) ∧
    (1 * 3 : Int) * 8 = 3 * (2 * 4) := by
  omega
