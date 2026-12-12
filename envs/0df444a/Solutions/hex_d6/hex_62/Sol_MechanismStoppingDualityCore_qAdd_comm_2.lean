-- Prove2me | solution 2 for MechanismStoppingDualityCore.qAdd_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:05:24.002526+00:00
-- url     : https://prove2.me/submissions/30edac04-d591-436f-a26d-e590d4bd9bbb

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a b : RatQ) : qEq (qAdd a b) (qAdd b a) := by
  simp only [qEq, qAdd, Int.natCast_mul]; grind
