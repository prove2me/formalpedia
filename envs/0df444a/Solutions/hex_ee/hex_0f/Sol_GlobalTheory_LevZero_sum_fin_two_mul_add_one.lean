-- Prove2me | solution 1 for GlobalTheory.LevZero.sum_fin_two_mul_add_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:36:03.05987+00:00
-- url     : https://prove2.me/submissions/a41f9747-6148-4267-9f35-c6c8c5ce254f

import Mathlib
set_option autoImplicit false
theorem solution {M : Type*} [AddCommMonoid M] {ρ n : ℕ} (hn : n = 2 * ρ + 1) (f : Fin n → M)
    (a b : Fin ρ → M) (m : M) (ha : ∀ (i : Fin ρ) (j : Fin n), j.1 = i.1 → f j = a i) (hm : ∀ j : Fin n, j.1 = ρ → f j = m)
    (hb : ∀ (i : Fin ρ) (j : Fin n), j.1 + i.1 = 2 * ρ → f j = b i) :
    ∑ j, f j = ∑ i, a i + m + ∑ i, b i := by
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < ρ) f
  have h2 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin n => ¬ j.1 < ρ))
    (fun j : Fin n => j.1 = ρ) f
  have hA : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < ρ), f j = ∑ i, a i := by
    refine Finset.sum_bij (fun j hj => ⟨j.1, by simpa using hj⟩) ?_ ?_ ?_ ?_
    · intro j _; simp
    · intro j _ k _ h; apply Fin.ext; simpa using congrArg Fin.val h
    · intro i _
      exact ⟨⟨i.1, by omega⟩, by simp, rfl⟩
    · intro j hj; exact ha _ _ rfl
  have hM : ∑ j ∈ (Finset.univ.filter (fun j : Fin n => ¬ j.1 < ρ)).filter (fun j : Fin n => j.1 = ρ), f j = m := by
    have : (Finset.univ.filter (fun j : Fin n => ¬ j.1 < ρ)).filter (fun j : Fin n => j.1 = ρ) = {⟨ρ, by omega⟩} := by
      ext j; simp [Fin.ext_iff]; omega
    rw [this, Finset.sum_singleton]
    exact hm _ rfl
  have hB : ∑ j ∈ (Finset.univ.filter (fun j : Fin n => ¬ j.1 < ρ)).filter (fun j : Fin n => ¬ j.1 = ρ), f j = ∑ i, b i := by
    refine Finset.sum_bij (fun j hj => (⟨2 * ρ - j.1, by simp at hj; omega⟩ : Fin ρ)) ?_ ?_ ?_ ?_
    · intro j _; simp
    · intro j hj k hk h
      simp at hj hk
      apply Fin.ext
      have := congrArg Fin.val h
      simp at this
      omega
    · intro i _
      refine ⟨⟨2 * ρ - i.1, by omega⟩, ?_, ?_⟩
      · simp; omega
      · apply Fin.ext; simp; omega
    · intro j hj
      simp at hj
      exact hb _ _ (by simp; omega)
  rw [← h1, hA, ← hM, ← hB, add_assoc, h2]
