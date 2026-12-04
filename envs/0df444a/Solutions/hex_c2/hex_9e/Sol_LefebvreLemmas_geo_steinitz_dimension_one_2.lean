-- Prove2me | solution 2 for LefebvreLemmas.geo_steinitz_dimension_one
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:52:05.400201+00:00
-- url     : https://prove2.me/submissions/594e6373-1921-494f-a18a-2b9bbfe921c9

import Mathlib

set_option autoImplicit false

private theorem possum (l : List ℝ) (hne : l ≠ []) (h : ∀ x ∈ l, 0 < x) : 0 < l.sum := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h1 : 0 ≤ t.sum := by
    have ht : ∀ y ∈ t, 0 < y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    clear h hne
    induction t with
    | nil => simp
    | cons y u ih =>
      rw [List.sum_cons]
      have := ih (fun z hz => ht z (List.mem_cons_of_mem _ hz))
      linarith [ht y (by simp)]
  rw [List.sum_cons]
  linarith [h x (by simp)]

private theorem negsum (l : List ℝ) (hne : l ≠ []) (h : ∀ x ∈ l, x < 0) : l.sum < 0 := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h1 : t.sum ≤ 0 := by
    have ht : ∀ y ∈ t, y < 0 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    clear h hne
    induction t with
    | nil => simp
    | cons y u ih =>
      rw [List.sum_cons]
      have := ih (fun z hz => ht z (List.mem_cons_of_mem _ hz))
      linarith [ht y (by simp)]
  rw [List.sum_cons]
  linarith [h x (by simp)]

private theorem steinAux (n : ℕ) : ∀ (l : List ℝ) (s : ℝ), l.length = n → (∀ x ∈ l, |x| ≤ 1) →
    |s| ≤ 1 → s + l.sum = 0 → ∃ l' : List ℝ, l'.Perm l ∧ ∀ k, |s + (l'.take k).sum| ≤ 1 := by
  classical
  induction n with
  | zero =>
    intro l s hlen _ hs _
    refine ⟨l, List.Perm.refl _, fun k => ?_⟩
    rw [List.length_eq_zero_iff.1 hlen]
    simpa using hs
  | succ n ih =>
    intro l s hlen hl hs hsum
    have hne : l ≠ [] := by
      intro h
      rw [h] at hlen
      simp at hlen
    have hx : ∃ x ∈ l, |s + x| ≤ 1 := by
      by_contra hcon
      simp only [not_exists, not_and, not_le] at hcon
      rcases le_total 0 s with h0 | h0
      · have hpos : ∀ x ∈ l, 0 < x := by
          intro x hx
          by_contra h
          have h1 := hcon x hx
          have h2 := hl x hx
          rw [abs_le] at hs h2
          rw [lt_abs] at h1
          rcases h1 with h1 | h1 <;> linarith
        have := possum l hne hpos
        linarith
      · have hneg : ∀ x ∈ l, x < 0 := by
          intro x hx
          by_contra h
          have h1 := hcon x hx
          have h2 := hl x hx
          rw [abs_le] at hs h2
          rw [lt_abs] at h1
          rcases h1 with h1 | h1 <;> linarith
        have := negsum l hne hneg
        linarith
    obtain ⟨x, hxl, hxs⟩ := hx
    have herase := List.sum_erase hxl
    obtain ⟨l', hperm, hpart⟩ := ih (l.erase x) (s + x)
      (by rw [List.length_erase_of_mem hxl, hlen]; rfl)
      (fun y hy => hl y (List.mem_of_mem_erase hy)) hxs (by linarith)
    refine ⟨x :: l', (hperm.cons x).trans (List.perm_cons_erase hxl).symm, fun k => ?_⟩
    cases k with
    | zero => simpa using hs
    | succ k =>
      rw [List.take_succ_cons, List.sum_cons, ← add_assoc]
      exact hpart k

theorem solution (l : List ℝ) (hl : ∀ x ∈ l, |x| ≤ 1) (hs : l.sum = 0) :
    ∃ l' : List ℝ, l'.Perm l ∧ ∀ k, |(l'.take k).sum| ≤ 1 := by
  obtain ⟨l', hp, hk⟩ := steinAux l.length l 0 rfl hl (by simp) (by simp [hs])
  exact ⟨l', hp, fun k => by simpa using hk k⟩
