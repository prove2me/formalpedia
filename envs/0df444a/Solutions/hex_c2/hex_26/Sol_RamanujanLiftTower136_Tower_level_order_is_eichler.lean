-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.level_order_is_eichler
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:03:40.45145+00:00
-- url     : https://prove2.me/submissions/681622a6-5f53-4549-9232-3eca5303398d

import Definitions.hex_16.hex_83.Def_RLT136_LibC

open RamanujanLiftTower136.Tower in
theorem solution (n : ℕ) : RamanujanLiftTower136.Tower.eichlerLevel (RamanujanLiftTower136.Tower.levelOrder n) (n+2) :=
  level_order_is_eichler_K n
