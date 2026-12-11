-- Prove2me | solution 1 for CoadjointFlagSync.pi5_det_zero_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:42:01.76222+00:00
-- url     : https://prove2.me/submissions/1a83eefe-0497-44ba-814c-c8fdc908bbfb

import Mathlib
import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965
open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (u : Int) :
    ZSqrt5.sub (ZSqrt5.mul (ZSqrt5.mk (-5 * u) u) (ZSqrt5.mk (-5 * u) u))
               (ZSqrt5.mk (30 * u * u) (-10 * u * u))
      = ZSqrt5.ofInt 0 := by
  simp only [ZSqrt5.sub, ZSqrt5.mul, ZSqrt5.ofInt]
  congr 1 <;> ring
