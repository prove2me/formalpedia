-- Prove2me | solution 1 for CondExpCurvatureJump.cm_scaling_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:31:33.955144+00:00
-- url     : https://prove2.me/submissions/0f247f7f-e2b9-4f04-8c4c-3f0b4d104f4e

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution :
    (36091560 * 4800 = (173239488000 : Int)) ∧
    (974472120 * 1600 = 9 * (173239488000 : Int)) ∧
    (40782565 * 7718400 = 1817 * (173239488000 : Int)) ∧
    (241181910 * 28729600 = 39997 * (173239488000 : Int)) ∧
    (240964227 * 287296000 = 399609 * (173239488000 : Int)) := by decide
