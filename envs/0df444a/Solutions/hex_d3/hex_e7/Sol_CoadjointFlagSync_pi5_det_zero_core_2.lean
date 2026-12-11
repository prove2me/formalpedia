-- Prove2me | solution 2 for CoadjointFlagSync.pi5_det_zero_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:31:40.120107+00:00
-- url     : https://prove2.me/submissions/ce2410fe-c652-4be4-b9f3-8cf7fa43a3d0

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965
import Theorems.hex_26.hex_b3.Thm_CoadjointFlagSync_mul_pair_sq

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (u : Int) :
    ZSqrt5.sub (ZSqrt5.mul (ZSqrt5.mk (-5 * u) u) (ZSqrt5.mk (-5 * u) u))
               (ZSqrt5.mk (30 * u * u) (-10 * u * u))
      = ZSqrt5.ofInt 0 := by
  dsimp only [ZSqrt5.sub, ZSqrt5.mul, ZSqrt5.ofInt]
  have hr : (-5 * u) * (-5 * u) + 5 * u * u - 30 * u * u = 0 := by
    have h1 : (-5 * u) * (-5 * u) = 25 * (u * u) := by
      rw [mul_pair_sq (-5) u]
      have : (-5 : Int) * (-5) = 25 := by omega
      rw [this]
    have h2 : 5 * u * u = 5 * (u * u) := Int.mul_assoc 5 u u
    have h3 : 30 * u * u = 30 * (u * u) := Int.mul_assoc 30 u u
    rw [h1, h2, h3]
    omega
  have hi : (-5 * u) * u + u * (-5 * u) - (-10 * u * u) = 0 := by
    have h1 : (-5 * u) * u = -5 * (u * u) := Int.mul_assoc (-5) u u
    have h2 : u * (-5 * u) = -5 * (u * u) := by
      rw [Int.mul_comm u (-5 * u), Int.mul_assoc (-5) u u]
    have h3 : -10 * u * u = -10 * (u * u) := Int.mul_assoc (-10) u u
    rw [h1, h2, h3]
    omega
  rw [hr, hi]
