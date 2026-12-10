-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.add_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:19:19.14873+00:00
-- url     : https://prove2.me/submissions/659f81a2-375e-45c8-9525-fa18c5bb10f0

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a b c : RatQ) : (a + b) + c ≈ a + (b + c) := by
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * ((b.den * c.den : Nat) : Int) + (b.num * c.den + c.num * b.den) * a.den) *
         (((a.den * b.den) * c.den : Nat) : Int)
  have hden : ((a.den * (b.den * c.den) : Nat) : Int) = (((a.den * b.den) * c.den : Nat) : Int) := by
    rw [Nat.mul_assoc]
  rw [hden]
  apply congrArg (· * (((a.den * b.den) * c.den : Nat) : Int))
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc]
  rw [Int.add_assoc]
  rw [Int.mul_comm (a.den : Int) (c.den : Int), Int.mul_comm (a.den : Int) (b.den : Int)]
