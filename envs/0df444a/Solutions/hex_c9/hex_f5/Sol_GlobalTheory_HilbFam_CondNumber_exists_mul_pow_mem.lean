-- Prove2me | solution 1 for GlobalTheory.HilbFam.CondNumber.exists_mul_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:43:59.774347+00:00
-- url     : https://prove2.me/submissions/36cafd08-2ec7-4875-beb6-8515a569057c

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {K : Type} [Field K] [NumberField K] {l : ℕ} (hl : l.Prime) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : ∃ M j : ℕ, ¬ l ∣ M ∧ (M : 𝓞 K) * (l : 𝓞 K) ^ j ∈ I := by
  have hN : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  obtain ⟨j, M, hM, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN l hl.ne_one
  refine ⟨M, j, hM, ?_⟩
  have := Ideal.absNorm_mem I
  rw [he] at this
  push_cast at this
  rw [mul_comm]
  exact this
