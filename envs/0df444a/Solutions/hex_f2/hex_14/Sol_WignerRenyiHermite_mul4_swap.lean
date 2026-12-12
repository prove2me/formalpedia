-- Prove2me | solution 1 for WignerRenyiHermite.mul4_swap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:22:34.656108+00:00
-- url     : https://prove2.me/submissions/f1735239-6f1d-4716-9077-fa5cdb636a47

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (a b c d : Int) : a * c * (b * d) = a * b * (c * d) := by
  rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc c b d, Int.mul_comm c b, Int.mul_assoc]
