-- Prove2me | solution 1 for BornRigidity.simplex_cubic_pos_d_ge_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:34:30.638911+00:00
-- url     : https://prove2.me/submissions/1459ef98-06be-4ec4-807c-8be9ad4969b2

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution (m : Nat) :
    let d : Int := (m : Int) + 5
    d * d * d - 5 * d * d + d + 4 = (m : Int)^3 + 10 * (m : Int)^2 + 26 * (m : Int) + 9 ∧
    d * d * d - 5 * d * d + d + 4 > 0 := by
  dsimp only
  let x : Int := (m : Int)
  change (x + 5) * (x + 5) * (x + 5) - 5 * (x + 5) * (x + 5) + (x + 5) + 4 = x^3 + 10 * x^2 + 26 * x + 9 ∧ (x + 5) * (x + 5) * (x + 5) - 5 * (x + 5) * (x + 5) + (x + 5) + 4 > 0
  have hpow3 : x^3 = x * x * x := by simp [Int.pow_succ, Int.mul_assoc]
  have hpow2 : x^2 = x * x := by simp [Int.pow_succ]
  have h5x : x * 5 = 5 * x := Int.mul_comm x 5
  have h5xx : x * 5 * x = 5 * (x * x) := by
    rw [h5x, Int.mul_assoc]
  have hx5x : 5 * x * x = 5 * (x * x) := Int.mul_assoc 5 x x
  have hxx5 : x * x * 5 = 5 * (x * x) := Int.mul_comm (x * x) 5
  have hid : (x + 5) * (x + 5) * (x + 5) - 5 * (x + 5) * (x + 5) + (x + 5) + 4 =
      x^3 + 10 * x^2 + 26 * x + 9 := by
    rw [hpow3, hpow2]
    simp only [Int.add_mul, Int.mul_add]
    rw [h5xx, hx5x, hxx5, h5x]
    omega
  refine ⟨hid, ?_⟩
  rw [hid, hpow3, hpow2]
  have hx : (0 : Int) <= x := Int.natCast_nonneg m
  have hx2 : (0 : Int) <= x * x := Int.mul_nonneg hx hx
  have hx3 : (0 : Int) <= x * x * x := Int.mul_nonneg hx2 hx
  omega
