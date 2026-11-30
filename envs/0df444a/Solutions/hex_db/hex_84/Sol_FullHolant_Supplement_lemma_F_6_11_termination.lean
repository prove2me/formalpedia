-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_11_termination
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:19:53.62571+00:00
-- url     : https://prove2.me/submissions/eff368a0-9739-460b-b4c7-5bc98e251fe9

import Mathlib

set_option autoImplicit false

theorem solution
    {G : Type} [Group G] (C₀ : ℕ) :
    ¬ ∃ (H : ℕ → Subgroup G) (ν : ℕ → ℕ),
      (∀ i, (H i : Set G).Finite ∧ (H i : Set G).ncard ≤ C₀ ∧ 3 ≤ ν i) ∧
      (∀ i, H i ≤ H (i + 1) ∧ ν (i + 1) ≤ ν i ∧ (H i ≠ H (i + 1) ∨ ν (i + 1) ≠ ν i)) := by
  rintro ⟨H, ν, hfin, hstep⟩
  set Φ : ℕ → ℕ := fun i => (C₀ - (H i : Set G).ncard) + ν i with hΦ
  have hdec : ∀ i, Φ (i + 1) < Φ i := by
    intro i
    obtain ⟨hle, hν, hs⟩ := hstep i
    have hmono : (H i : Set G).ncard ≤ (H (i + 1) : Set G).ncard :=
      Set.ncard_le_ncard (fun x hx => hle hx) (hfin (i + 1)).1
    have hb := (hfin (i + 1)).2.1
    rcases hs with hne | hne
    · have hss : (H i : Set G) ⊂ (H (i + 1) : Set G) := by
        refine ⟨fun x hx => hle hx, fun h => hne ?_⟩
        exact le_antisymm hle (fun x hx => h hx)
      have hlt := Set.ncard_lt_ncard hss (hfin (i + 1)).1
      simp only [hΦ]; omega
    · simp only [hΦ]; omega
  have : ∀ n, Φ n + n ≤ Φ 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => have := hdec n; omega
  have := this (Φ 0 + 1); omega
