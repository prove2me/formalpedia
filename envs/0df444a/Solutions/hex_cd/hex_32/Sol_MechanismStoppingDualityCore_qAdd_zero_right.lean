-- Prove2me | solution 1 for MechanismStoppingDualityCore.qAdd_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:04:41.791044+00:00
-- url     : https://prove2.me/submissions/eef4d019-8f20-4d08-9edb-3189fb5d63ad

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a : RatQ) : qEq (qAdd a qZero) a := by
  simp [qEq, qAdd, qZero]
