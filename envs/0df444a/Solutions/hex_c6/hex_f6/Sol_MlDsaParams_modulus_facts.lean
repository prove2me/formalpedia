-- Prove2me | solution 1 for MlDsaParams.modulus_facts
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T00:13:25.918171+00:00
-- url     : https://prove2.me/submissions/3f3b9c6d-215a-4111-8715-96ff1b8b3691

import Mathlib
import Definitions.hex_84.hex_d9.Def_MlDsaParams

private theorem pow256 : ((1753 : ℕ) : ZMod 8380417) ^ 256 = -1 := by
  have h : ((1753 ^ 256 : ℕ) : ZMod 8380417) = ((8380416 : ℕ) : ZMod 8380417) := by
    rw [← ZMod.natCast_mod (1753 ^ 256) 8380417,
      show 1753 ^ 256 % 8380417 = 8380416 by norm_num]
  have h2 : ((8380416 : ℕ) : ZMod 8380417) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have := ZMod.natCast_self (8380417 : ℕ)
    exact_mod_cast this
  rw [← Nat.cast_pow, h, h2]

private theorem key_facts :
    Nat.Prime 8380417 ∧ (((1753 : ℕ) : ZMod 8380417) ^ 256 = -1) ∧
      orderOf ((1753 : ℕ) : ZMod 8380417) = 512 := by
  refine ⟨by norm_num, pow256, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (2 < 8380417) := ⟨by norm_num⟩
  have h512 : ((1753 : ℕ) : ZMod 8380417) ^ 512 = 1 := by
    rw [show 512 = 256 * 2 from rfl, pow_mul, pow256]; norm_num
  have hne : ¬ ((1753 : ℕ) : ZMod 8380417) ^ 256 = 1 := by
    rw [pow256]; exact ZMod.neg_one_ne_one
  have h := orderOf_eq_prime_pow (p := 2) (n := 8) (x := ((1753 : ℕ) : ZMod 8380417))
    (by simpa using hne) (by simpa using h512)
  simpa using h

theorem solution :
    ∀ P ∈ [MlDsaParams.mlDsa44, MlDsaParams.mlDsa65, MlDsaParams.mlDsa87],
      Nat.Prime P.q ∧ ((P.zeta : ZMod P.q) ^ 256 = -1) ∧ orderOf (P.zeta : ZMod P.q) = 512 := by
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl <;> exact key_facts
