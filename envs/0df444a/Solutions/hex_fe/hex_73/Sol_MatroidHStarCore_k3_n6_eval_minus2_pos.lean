-- Prove2me | solution 1 for MatroidHStarCore.k3_n6_eval_minus2_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:33:03.817759+00:00
-- url     : https://prove2.me/submissions/35ec79c5-af3a-4c2d-a7db-59a1396ed8d6

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (lam : Int) (hlam : lam ≤ 4) :
    2 ≤ (-2 : Int) ^ 2 + (14 - lam) * (-2) + (34 - 4 * lam) := by nlinarith
