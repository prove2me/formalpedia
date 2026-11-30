-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_5_3_sipser_tree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:35:42.6829+00:00
-- url     : https://prove2.me/submissions/f28a0781-eb4b-4ec3-aced-9fc896e82707

import Mathlib

theorem solution {V : Type} (f : V → Option V) (S : Set V) (r : V) (hr : f r = none) :
    let g : Option V → Option V := fun o => o.bind f
    let G2 : Set V := {v | ∃ n, g^[n] (some v) = some r ∧ ∀ i ≤ n, ∃ w ∈ S, g^[i] (some v) = some w}
    (∀ v ∈ G2, v ≠ r → ∃ w ∈ G2, f v = some w) ∧
    (∀ v ∈ G2, ∀ m, 0 < m → g^[m] (some v) ≠ some v) ∧
    (∀ v ∈ G2, ∀ n n', g^[n] (some v) = some r → g^[n'] (some v) = some r → n = n') := by
  intro g G2
  have gnone : ∀ m, g^[m] none = none := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply']; simp [ih, g]
  have groot : ∀ m, 0 < m → g^[m] (some r) = none := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply]; simp [g, hr, gnone]
  have after : ∀ v n, g^[n] (some v) = some r → ∀ m, n < m → g^[m] (some v) = none := by
    intro v n hn m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + n := ⟨m - n, by omega⟩
    rw [Function.iterate_add_apply, hn]; exact groot k (by omega)
  have uniq : ∀ v n n', g^[n] (some v) = some r → g^[n'] (some v) = some r → n = n' := by
    intro v n n' h h'
    rcases lt_trichotomy n n' with hlt | heq | hgt
    · rw [after v n h n' hlt] at h'; cases h'
    · exact heq
    · rw [after v n' h' n hgt] at h; cases h
  refine ⟨?_, ?_, fun v _ n n' => uniq v n n'⟩
  · rintro v ⟨n, hn, hS⟩ hvr
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn; exact hvr hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply] at hn
    cases hfv : f v with
    | none =>
      have : g (some v) = none := by simp [g, hfv]
      rw [this, gnone] at hn; cases hn
    | some w =>
      have hg : g (some v) = some w := by simp [g, hfv]
      rw [hg] at hn
      refine ⟨w, ⟨k, hn, fun i hi => ?_⟩, rfl⟩
      obtain ⟨u, hu, hu'⟩ := hS (i + 1) (by omega)
      rw [Function.iterate_succ_apply, hg] at hu'
      exact ⟨u, hu, hu'⟩
  · rintro v ⟨n, hn, -⟩ m hm hcyc
    have hk : ∀ k, g^[k * m] (some v) = some v := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hcyc, ih]
    have := after v n hn ((n + 1) * m) (by nlinarith)
    rw [hk] at this; cases this
