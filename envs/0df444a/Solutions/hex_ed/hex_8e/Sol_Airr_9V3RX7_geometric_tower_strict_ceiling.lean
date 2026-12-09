-- Prove2me | solution 1 for Airr_9V3RX7.geometric_tower_strict_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:20:42.265923+00:00
-- url     : https://prove2.me/submissions/3446cdfe-932a-442f-b9ac-a0f3e26e380b

import Theorems.hex_d5.hex_73.Thm_Airr_9V3RX7_my_pow2_pos

open Airr_9V3RX7

theorem solution :
    (∀ k : Nat, 2 ^ (k + 1) - 1 < 2 * 2 ^ k) ∧
    (2 ^ 1 - 1 = 1 ∧ 2 ^ 2 - 1 = 3 ∧ 2 ^ 3 - 1 = 7 ∧ 2 ^ 4 - 1 = 15 ∧ 2 ^ 8 - 1 = 255) := by
  refine ⟨?_, by decide⟩
  intro k
  have hpos : 0 < 2 ^ (k + 1) := my_pow2_pos (k + 1)
  have hmul : 2 ^ (k + 1) = 2 * 2 ^ k := by
    have h1 : 2 ^ (k + 1) = 2 ^ k * 2 := rfl
    rw [h1]
    exact Nat.mul_comm (2 ^ k) 2
  rw [← hmul]
  exact Nat.sub_lt hpos (Nat.zero_lt_succ 0)
