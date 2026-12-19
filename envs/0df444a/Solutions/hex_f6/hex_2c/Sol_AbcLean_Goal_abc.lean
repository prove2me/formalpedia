-- Prove2me | solution 1 for AbcLean.Goal.abc
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-19T15:47:40.457807+00:00
-- url     : https://prove2.me/submissions/0394ad72-cf9b-4cea-afe9-347eaaa19d25

import Mathlib
import Definitions.hex_3d.hex_0e.Def_ABCEffective
import Theorems.hex_3a.hex_80.Thm_OAI_NumberTheory_ABC_Effective_explicit_abc_bound

open UniqueFactorizationMonoid

/-!
Reduction of the goal card AbcLean.Goal.abc (f62c79d3) to the Proved ATG card
OAI.NumberTheory.ABC.Effective.explicit_abc_bound (3a80afcc). The witness is the cutoff from
Definitions.Def_ABCEffective; the only obligation is that the donor's radical and the
UniqueFactorizationMonoid radical are the same Finset product of prime factors.
-/

theorem solution :
  ∀ {ε : ℝ} (hε : 0 < ε),
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) := by
  intro ε hε
  refine ⟨(OAI.NumberTheory.ABC.Effective.cutoff ε : ℝ), ?_⟩
  intro a b c ha hb hcop hadd
  have hrad : OAI.NumberTheory.ABC.radical (a * b * c) = radical (a * b * c) := by
    rw [Nat.radical_eq_prod_primeFactors]
    rfl
  have h := OAI.NumberTheory.ABC.Effective.explicit_abc_bound ε hε a b c ha hb hadd hcop
  rw [hrad] at h
  exact h
