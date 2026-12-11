-- Prove2me | solution 1 for MetricGraphVertexZetaSharp.cdn_sign_classification_all_d_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:27:15.065141+00:00
-- url     : https://prove2.me/submissions/6767191a-51ab-494b-9bbd-d7ed40fd7d08

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F
import Theorems.hex_0e.hex_eb.Thm_MetricGraphVertexZetaSharp_bound_state_above_continuum
import Theorems.hex_1c.hex_63.Thm_MetricGraphVertexZetaSharp_pow_le_pow_left_nat

open MetricGraphVertexZetaSharp

theorem solution (d n : Nat) (hd : d >= 1) (hn : n >= 1) :
    (d = 2 → 2 * (4 * (d - 1)) ^ n = d * (d * d) ^ n) ∧
    (d ≠ 2 → 2 * (4 * (d - 1)) ^ n < d * (d * d) ^ n) := by
  refine ⟨?_, ?_⟩
  · intro h2
    subst h2
    rfl
  · intro hne
    have hcases : d = 1 ∨ d >= 3 := by omega
    rcases hcases with h1 | h3
    · subst h1
      have hpow0 : (4 * (1 - 1)) ^ n = 0 := by
        cases n with
        | zero => omega
        | succ n' => simp [Nat.pow_succ]
      have hpow1 : (1 * 1) ^ n = 1 := Nat.one_pow n
      rw [hpow0, hpow1]
      omega
    · have hlt : 4 * (d - 1) <= d * d := Nat.le_of_lt (bound_state_above_continuum d h3)
      have hpow : (4 * (d - 1)) ^ n <= (d * d) ^ n := pow_le_pow_left_nat hlt n
      have hpos : (d * d) ^ n >= 1 := by
        have hdd : 1 <= d * d := by
          have : d * d >= 9 := Nat.mul_le_mul h3 h3
          omega
        have h1 : 1 ^ n <= (d * d) ^ n := pow_le_pow_left_nat hdd n
        rw [Nat.one_pow] at h1
        exact h1
      have h2 : 2 * (4 * (d - 1)) ^ n <= 2 * (d * d) ^ n := Nat.mul_le_mul_left 2 hpow
      have h3m : 3 * (d * d) ^ n <= d * (d * d) ^ n := Nat.mul_le_mul_right ((d * d) ^ n) h3
      omega
