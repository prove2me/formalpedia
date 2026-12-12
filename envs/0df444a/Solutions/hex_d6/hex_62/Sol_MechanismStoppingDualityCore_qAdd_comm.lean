-- Prove2me | solution 1 for MechanismStoppingDualityCore.qAdd_comm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:04:43.82247+00:00
-- url     : https://prove2.me/submissions/d413a12d-d473-429a-8a9a-7b2641467980

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a b : RatQ) : qEq (qAdd a b) (qAdd b a) := by
  simp only [qEq, qAdd]; push_cast; rw [Int.add_comm (b.num * _), Int.mul_comm (b.den : Int)]
