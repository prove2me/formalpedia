-- Prove2me | solution 1 for consecutive_prime_powers
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T08:30:48.175405+00:00
-- url     : https://prove2.me/submissions/4a314358-bfb6-417d-8c18-0221e23a5239
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_b4.hex_ae.Thm_ABC_consecutive_prime_powers_base_bound
import Theorems.hex_cf.hex_bb.Thm_ABC_consecutive_prime_powers_fixed_base

open scoped BigOperators

theorem solution :
    {(a, b) : ℕ × ℕ | 1 < a ∧ 1 < b ∧
      ∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ a ^ m + 1 = b ^ n}.Finite := by
  classical
  have hB : {b : ℕ | 1 < b ∧ ∃ a m n : ℕ, 1 < a ∧ 2 ≤ m ∧ 2 ≤ n ∧ a ^ m + 1 = b ^ n}.Finite :=
    ABC.consecutive_prime_powers_base_bound
  have hS : ∀ b : ℕ, 1 < b →
      {a : ℕ | 1 < a ∧ ∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ a ^ m + 1 = b ^ n}.Finite :=
    fun b hb => ABC.consecutive_prime_powers_fixed_base b hb
  refine (hB.biUnion (fun b hbB => (hS b hbB.1).prod (Set.finite_singleton b))).subset ?_
  rintro ⟨a, b⟩ ⟨ha, hb, m, n, hm, hn, heq⟩
  refine Set.mem_iUnion₂.mpr ⟨b, ⟨hb, a, m, n, ha, hm, hn, heq⟩, ?_⟩
  exact ⟨⟨ha, m, n, hm, hn, heq⟩, rfl⟩
