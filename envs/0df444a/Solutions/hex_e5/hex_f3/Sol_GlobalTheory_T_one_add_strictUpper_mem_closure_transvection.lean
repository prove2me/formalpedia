-- Prove2me | solution 1 for GlobalTheory.T.one_add_strictUpper_mem_closure_transvection
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:44:50.143668+00:00
-- url     : https://prove2.me/submissions/d7bfb26c-f91b-4264-99e1-8b318fd1b115

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution : ∀ (R : Type) [CommRing R] (N : ℕ) (c : Matrix (Fin N) (Fin N) R), (∀ a b, b ≤ a → c a b = 0) → 1 + c ∈ Submonoid.closure {M | ∃ (a b : Fin N) (r : R), a ≠ b ∧ M = Matrix.transvection a b r} := by
  intro R _ N c hc
  classical
  have key : ∀ s : Finset (Fin N × Fin N), (∀ p ∈ s, p.1 < p.2) →
      (1 + Matrix.of fun a b => if (a, b) ∈ s then c a b else 0) ∈ Submonoid.closure {M | ∃ (a b : Fin N) (r : R), a ≠ b ∧ M = Matrix.transvection a b r} := by
    intro s
    refine Finset.induction_on_max_value (fun p : Fin N × Fin N => p.2) s ?_ ?_
    · intro _
      have : (Matrix.of fun a b => if (a, b) ∈ (∅ : Finset (Fin N × Fin N)) then c a b else 0) = 0 := by
        ext i j; simp
      rw [this, add_zero]; exact one_mem _
    · intro p s hp hmax ih hs
      have hs' : ∀ q ∈ s, q.1 < q.2 := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hp1 : p.1 < p.2 := hs p (Finset.mem_insert_self _ _)
      have ih' := ih hs'
      set y : Matrix (Fin N) (Fin N) R := Matrix.of fun a b => if (a, b) ∈ s then c a b else 0 with hy
      set x : Matrix (Fin N) (Fin N) R := Matrix.single p.1 p.2 (c p.1 p.2) with hx
      have eq : (Matrix.of fun a b => if (a, b) ∈ insert p s then c a b else 0) = x + y := by
        ext i j
        by_cases h : (i, j) = p
        · subst h
          simp [hx, hy, Matrix.single_apply, hp]
        · have h' : ¬ (i = p.1 ∧ j = p.2) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
          simp [hx, hy, Matrix.single_apply, h, Finset.mem_insert]
          intro h1 h2; exact absurd ⟨h1.symm, h2.symm⟩ h'
      have hxy : x * y = 0 := by
        ext i j
        rw [Matrix.mul_apply]
        simp only [Matrix.zero_apply]
        apply Finset.sum_eq_zero
        intro k _
        simp only [hx, hy, Matrix.single_apply, Matrix.of_apply]
        split_ifs with h1 h2
        · exfalso
          have := lt_of_lt_of_le (hs' _ h2) (hmax _ h2)
          simp only [] at this
          rw [h1.2] at this
          exact lt_irrefl _ this
        all_goals simp
      have htv : 1 + x ∈ Submonoid.closure {M | ∃ (a b : Fin N) (r : R), a ≠ b ∧ M = Matrix.transvection a b r} :=
        Submonoid.subset_closure ⟨p.1, p.2, c p.1 p.2, ne_of_lt hp1, rfl⟩
      rw [eq]
      have : 1 + (x + y) = (1 + x) * (1 + y) := by
        rw [show (1 + x) * (1 + y) = 1 + x + y + x * y by noncomm_ring, hxy]; abel
      rw [this]
      exact Submonoid.mul_mem _ htv ih'
  have := key (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)) (by intro p hp; simpa using hp)
  have hc' : c = Matrix.of fun a b => if (a, b) ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2) then c a b else 0 := by
    ext a b
    by_cases h : a < b
    · simp [h]
    · simp [h, hc a b (not_lt.mp h)]
  rw [hc']; exact this
