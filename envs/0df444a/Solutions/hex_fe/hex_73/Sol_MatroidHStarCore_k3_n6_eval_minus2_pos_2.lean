-- Prove2me | solution 2 for MatroidHStarCore.k3_n6_eval_minus2_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:34:49.152841+00:00
-- url     : https://prove2.me/submissions/8f369b17-40b6-4d1f-9649-cb42ef45c1ea

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (lam : Int) (hlam : lam ≤ 4) :
    2 ≤ (-2 : Int) ^ 2 + (14 - lam) * (-2) + (34 - 4 * lam) := by
  omega
