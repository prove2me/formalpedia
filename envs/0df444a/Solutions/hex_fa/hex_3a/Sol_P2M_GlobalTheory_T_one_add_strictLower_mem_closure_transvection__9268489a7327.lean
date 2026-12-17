-- Prove2me | solution 1 for P2M_GlobalTheory_T_one_add_strictLower_mem_closure_transvection__9268489a7327
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:08:52.544473+00:00
-- url     : https://prove2.me/submissions/c3e0ce2c-7cc1-4587-b33c-97729180f78d

import Mathlib
set_option maxHeartbeats 400000

theorem solution : ∀ (R : Type) [CommRing R] (N : ℕ) (c : Matrix (Fin N) (Fin N) R), (∀ a b, a ≤ b → c a b = 0) → 1 + c ∈ Submonoid.closure {M | ∃ (a b : Fin N) (r : R), a ≠ b ∧ M = Matrix.transvection a b r} := by
  intro R _ N c hc
  set S := Submonoid.closure {M | ∃ (a b : Fin N) (r : R), a ≠ b ∧ M = Matrix.transvection a b r} with hS
  let rowPart : ℕ → ℕ → Matrix (Fin N) (Fin N) R :=
    fun k l => Matrix.of fun a b => if a.val = k ∧ b.val < l then c a b else 0
  let entry : ℕ → ℕ → Matrix (Fin N) (Fin N) R :=
    fun k l => Matrix.of fun a b => if a.val = k ∧ b.val = l then c a b else 0
  let rowsLt : ℕ → Matrix (Fin N) (Fin N) R :=
    fun k => Matrix.of fun a b => if a.val < k then c a b else 0
  -- claim A
  have hA : ∀ k l, 1 + entry k l ∈ S := by
    intro k l
    by_cases h : ∃ a b : Fin N, a.val = k ∧ b.val = l ∧ b < a
    · obtain ⟨a, b, ha, hb, hba⟩ := h
      have he : entry k l = Matrix.single a b (c a b) := by
        ext x y
        simp only [entry, Matrix.of_apply, Matrix.single]
        by_cases hx : a = x <;> by_cases hy : b = y
        · subst hx; subst hy; simp [ha, hb]
        · subst hx
          have : ¬ (a.val = k ∧ y.val = l) := fun hh => hy (Fin.ext (by omega))
          simp [this, hy]
        · subst hy
          have : ¬ (x.val = k ∧ b.val = l) := fun hh => hx (Fin.ext (by omega))
          simp [this, hx]
        · have : ¬ (x.val = k ∧ y.val = l) := fun hh => hx (Fin.ext (by omega))
          simp [this, hx]
      have : 1 + entry k l = Matrix.transvection a b (c a b) := by
        rw [he]; rfl
      rw [this]
      exact Submonoid.subset_closure ⟨a, b, c a b, ne_of_gt hba, rfl⟩
    · have he : entry k l = 0 := by
        ext x y
        simp only [entry, Matrix.of_apply, Matrix.zero_apply]
        split_ifs with hh
        · apply hc
          by_contra hn
          exact h ⟨x, y, hh.1, hh.2, not_le.mp hn⟩
        · rfl
      rw [he, add_zero]; exact S.one_mem
  -- claim B
  have hB : ∀ k l, (1 + rowPart k l) * (1 + entry k l) = 1 + rowPart k (l + 1) := by
    intro k l
    have hz : rowPart k l * entry k l = 0 := by
      ext x y
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro z _
      simp only [rowPart, entry, Matrix.of_apply]
      by_cases h1 : x.val = k ∧ z.val < l
      · by_cases h2 : z.val = k ∧ y.val = l
        · have hxz : x = z := Fin.ext (by omega)
          subst hxz
          simp [hc x x le_rfl]
        · simp [h2]
      · simp [h1]
    have hs : rowPart k l + entry k l = rowPart k (l + 1) := by
      ext x y
      simp only [rowPart, entry, Matrix.of_apply, Matrix.add_apply]
      by_cases h1 : x.val = k
      · by_cases h2 : y.val < l
        · have : ¬ y.val = l := by omega
          simp [h1, h2, this, show y.val < l + 1 by omega]
        · by_cases h3 : y.val = l
          · simp [h1, h2, h3]
          · have : ¬ y.val < l + 1 := by omega
            simp [h1, h2, h3, this]
      · simp [h1]
    calc (1 + rowPart k l) * (1 + entry k l)
        = 1 + (rowPart k l + entry k l) + rowPart k l * entry k l := by
          noncomm_ring
      _ = 1 + rowPart k (l + 1) := by rw [hz, hs, add_zero]
  have hinner : ∀ k l, 1 + rowPart k l ∈ S := by
    intro k l
    induction l with
    | zero =>
      have : rowPart k 0 = 0 := by
        ext a b; simp [rowPart]
      rw [this, add_zero]; exact S.one_mem
    | succ l ih =>
      rw [← hB k l]
      exact S.mul_mem ih (hA k l)
  -- outer induction
  have hC : ∀ k, (1 + rowsLt k) * (1 + rowPart k N) = 1 + rowsLt (k + 1) := by
    intro k
    have hz : rowsLt k * rowPart k N = 0 := by
      ext x y
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro z _
      simp only [rowsLt, rowPart, Matrix.of_apply]
      by_cases h1 : x.val < k
      · by_cases h2 : z.val = k
        · have : c x z = 0 := hc x z (by rw [Fin.le_def]; omega)
          simp [this]
        · simp [h2]
      · simp [h1]
    have hs : rowsLt k + rowPart k N = rowsLt (k + 1) := by
      ext x y
      simp only [rowsLt, rowPart, Matrix.of_apply, Matrix.add_apply]
      by_cases h1 : x.val < k
      · have : ¬ x.val = k := by omega
        simp [h1, this, show x.val < k + 1 by omega]
      · by_cases h2 : x.val = k
        · simp [h1, h2, y.isLt]
        · have : ¬ x.val < k + 1 := by omega
          simp [h1, h2, this]
    calc (1 + rowsLt k) * (1 + rowPart k N)
        = 1 + (rowsLt k + rowPart k N) + rowsLt k * rowPart k N := by
          noncomm_ring
      _ = 1 + rowsLt (k + 1) := by rw [hz, hs, add_zero]
  have hout : ∀ k, 1 + rowsLt k ∈ S := by
    intro k
    induction k with
    | zero =>
      have : rowsLt 0 = 0 := by
        ext a b; simp [rowsLt]
      rw [this, add_zero]; exact S.one_mem
    | succ k ih =>
      rw [← hC k]
      exact S.mul_mem ih (hinner k N)
  have hfin : rowsLt N = c := by
    ext a b
    simp [rowsLt, a.isLt]
  have := hout N
  rwa [hfin] at this
