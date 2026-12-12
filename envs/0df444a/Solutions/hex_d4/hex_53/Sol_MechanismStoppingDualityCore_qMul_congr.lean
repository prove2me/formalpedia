-- Prove2me | solution 1 for MechanismStoppingDualityCore.qMul_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:07:55.832186+00:00
-- url     : https://prove2.me/submissions/e4c57a55-c7fd-40ba-a138-3210c760b2fb

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution {a a' b b' : RatQ} (ha : qEq a a') (hb : qEq b b') :
    qEq (qMul a b) (qMul a' b') := by
  simp only [qEq, qMul, Int.natCast_mul] at ha hb ⊢; grind
