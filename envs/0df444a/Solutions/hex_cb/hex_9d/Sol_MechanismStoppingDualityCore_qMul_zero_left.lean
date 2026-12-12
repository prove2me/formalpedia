-- Prove2me | solution 1 for MechanismStoppingDualityCore.qMul_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:06:31.572651+00:00
-- url     : https://prove2.me/submissions/72bf12b4-9194-4561-b8c1-289302d3aefe

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a : RatQ) : qEq (qMul qZero a) qZero := by
  simp only [qEq, qMul, qZero, Int.natCast_mul]; grind
