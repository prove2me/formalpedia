-- Prove2me | solution 2 for CondExpCurvatureJump.cm_scaling_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:32:31.725475+00:00
-- url     : https://prove2.me/submissions/4913e2d8-00a2-4752-8051-c1b74e99ea18

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution :
    (36091560 * 4800 = (173239488000 : Int)) ∧
    (974472120 * 1600 = 9 * (173239488000 : Int)) ∧
    (40782565 * 7718400 = 1817 * (173239488000 : Int)) ∧
    (241181910 * 28729600 = 39997 * (173239488000 : Int)) ∧
    (240964227 * 287296000 = 399609 * (173239488000 : Int)) := by
  omega
