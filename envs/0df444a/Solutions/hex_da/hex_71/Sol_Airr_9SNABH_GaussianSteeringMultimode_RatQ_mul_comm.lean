-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:20:16.350642+00:00
-- url     : https://prove2.me/submissions/7039d743-dbac-4da9-9add-86f70889ce5a

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a b : RatQ) : a * b ≈ b * a := by
  change (a.num * b.num) * ((b.den * a.den : Nat) : Int) = (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]
