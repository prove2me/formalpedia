-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.add_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:19:02.193111+00:00
-- url     : https://prove2.me/submissions/c776e8d8-b0d9-458e-b639-cdbd5e68e3f0

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a b : RatQ) : a + b ≈ b + a := by
  change (a.num * b.den + b.num * a.den) * ((b.den * a.den : Nat) : Int) =
         (b.num * a.den + a.num * b.den) * ((a.den * b.den : Nat) : Int)
  rw [Int.add_comm (a.num * b.den), Nat.mul_comm b.den a.den]
