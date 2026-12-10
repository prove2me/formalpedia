-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.mul_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:21:52.736297+00:00
-- url     : https://prove2.me/submissions/02d92dc6-2d84-4228-a54b-8e48780873eb

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a b c : RatQ) : a * (b + c) ≈ a * b + a * c := by
  change (a.num * (b.num * c.den + c.num * b.den)) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         ((a.num * b.num) * ((a.den * c.den : Nat) : Int) + (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have t1 : a.num * (b.num * (c.den : Int)) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)))
          = a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have t2 : a.num * (c.num * (b.den : Int)) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)))
          = a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [t1, t2]
