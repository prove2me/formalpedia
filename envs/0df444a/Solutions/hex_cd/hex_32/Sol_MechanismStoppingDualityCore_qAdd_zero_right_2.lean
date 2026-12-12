-- Prove2me | solution 2 for MechanismStoppingDualityCore.qAdd_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:05:35.324851+00:00
-- url     : https://prove2.me/submissions/bdb954e0-39f8-456f-88af-b7304c73265d

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a : RatQ) : qEq (qAdd a qZero) a := by
  simp only [qEq, qAdd, qZero, Int.natCast_mul]; grind
