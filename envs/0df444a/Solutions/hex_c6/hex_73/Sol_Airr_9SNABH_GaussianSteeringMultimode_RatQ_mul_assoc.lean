-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.mul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:20:33.260476+00:00
-- url     : https://prove2.me/submissions/41a691f0-5ea0-469b-8d7b-154b307c7b2f

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a b c : RatQ) : (a * b) * c ≈ a * (b * c) := by
  change ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc]
