-- Prove2me | solution 1 for TapeMulV2.unsigned_product_boundary_collision
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:01:59.287284+00:00
-- url     : https://prove2.me/submissions/7cad74aa-2115-4309-8d46-967a42d5fb99

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (n : Nat) (hn : 1 ≤ n) :
    let M := (2 ^ n - 1) ^ 2
    let a := 2 ^ n - 1
    a < 2 ^ n ∧ 0 < M ∧ (a * a) % M = 0 % M ∧ a * a ≠ 0 := by
  have hpow : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have ha_pos : 0 < 2 ^ n - 1 := by omega
  have hM_pos : 0 < (2 ^ n - 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_pos ha_pos ha_pos
  have hsq : (2 ^ n - 1) * (2 ^ n - 1) = (2 ^ n - 1) ^ 2 := (Nat.pow_two _).symm
  refine ⟨by omega, hM_pos, ?_, ?_⟩
  · rw [hsq, Nat.mod_self]; rfl
  · rw [hsq]; omega
