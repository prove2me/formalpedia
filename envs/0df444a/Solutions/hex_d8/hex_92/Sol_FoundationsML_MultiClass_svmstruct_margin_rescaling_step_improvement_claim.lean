-- Prove2me | solution 1 for FoundationsML.MultiClass.svmstruct_margin_rescaling_step_improvement_claim
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:21:55.803543+00:00
-- url     : https://prove2.me/submissions/dde20a78-da7d-4645-9180-3f0a20390b39

import Mathlib

open Finset

theorem solution : ¬ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type} [Fintype I] [DecidableEq I]
    (n : ℕ) (_hn : 0 < n) (C : ℝ) (_hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (_hΔ : ∀ r, 0 < Δ r) (α : I → ℝ) (_hα0 : ∀ r, 0 ≤ α r)
    (_hαC : ∀ i, ∑ r ∈ univ.filter (fun r => own r = i), α r ≤ C / n)
    (r₀ : I) (_hr₀ : α r₀ = 0) (ξ ε R : ℝ) (_hξ : 0 ≤ ξ) (_hε : 0 < ε)
    (_hR : ∀ r, own r = own r₀ → ‖v r‖ ≤ R)
    (_hact : ∀ r, own r = own r₀ → 0 < α r → Δ r - inner ℝ (∑ q, α q • v q) (v r) = ξ)
    (_hviol : ξ + ε ≤ Δ r₀ - inner ℝ (∑ q, α q • v q) (v r₀)),
    let Θ : (I → ℝ) → ℝ := fun a => ∑ r, Δ r * a r - 1 / 2 * ‖∑ r, a r • v r‖ ^ 2
    ∃ α' : I → ℝ, (∀ r, 0 ≤ α' r) ∧
      (∀ i, ∑ r ∈ univ.filter (fun r => own r = i), α' r ≤ C / n) ∧
      ε ^ 2 / (8 * R ^ 2) ≤ Θ α' - Θ α) := by
  intro h
  obtain ⟨α', h0, hC', hg⟩ := h (E := ℝ) (I := Unit) 1 one_pos (1 / 100) (by norm_num)
    (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => 0) (fun _ => le_rfl)
    (fun i => by simp) () rfl 0 (1 / 2) 1 le_rfl (by norm_num) (fun r _ => by simp)
    (fun r _ h => by simp at h) (by simp; norm_num)
  have h1 := hC' 0
  simp at h1 hg
  nlinarith [h0 ()]
