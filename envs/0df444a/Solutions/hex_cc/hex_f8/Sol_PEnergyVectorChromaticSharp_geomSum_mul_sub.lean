-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.geomSum_mul_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:28:04.734392+00:00
-- url     : https://prove2.me/submissions/c1a678d3-abb2-4986-b316-a9fa25ff15cb

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution (x y : Int) : ∀ n : Nat, (x - y) * geomSum x y n = x ^ n - y ^ n
  | 0 => by simp only [geomSum, Int.mul_zero, Int.pow_zero]; omega
  | n + 1 => by
      simp only [geomSum, Int.mul_add]
      have ih := solution x y n
      have h1 : (x - y) * (y * geomSum x y n) = y * ((x - y) * geomSum x y n) := by ac_rfl
      rw [h1, ih, Int.pow_succ x n, Int.pow_succ y n]
      simp only [Int.sub_mul, Int.mul_sub]
      have t1 : x * x ^ n = x ^ n * x := Int.mul_comm _ _
      have t2 : y * x ^ n = x ^ n * y := Int.mul_comm _ _
      have t3 : y * y ^ n = y ^ n * y := Int.mul_comm _ _
      rw [t1, t2, t3]; omega
