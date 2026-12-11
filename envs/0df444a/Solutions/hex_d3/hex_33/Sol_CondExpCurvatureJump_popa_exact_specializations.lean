-- Prove2me | solution 1 for CondExpCurvatureJump.popa_exact_specializations
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:29:19.353547+00:00
-- url     : https://prove2.me/submissions/e9d2a14e-166e-4b93-92d9-85461c522f26

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution :
    (3 + 2 : Int) * 12 = 5 * (4 * 3) ∧
    (4 + 2 : Int) * 8 = 3 * (4 * 4) ∧
    (1 * 3 : Int) * 8 = 3 * (2 * 4) := by decide
