-- Prove2me | solution 1 for FoundationsML.MultiClass.svmstruct_slack_rescaling_scale_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:36:24.228929+00:00
-- url     : https://prove2.me/submissions/907a0673-cf1b-49eb-8762-eff53195df61

import Mathlib

open Finset

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} (n : ℕ) (own : I → Fin n) (v : I → E) (Δ : I → ℝ) (hΔ : ∀ r, 0 < Δ r)
    (C η : ℝ) (hη : 0 < η) :
    let Feas : (I → ℝ) → E → (Fin n → ℝ) → Prop := fun L w ξ =>
      (∀ i, 0 ≤ ξ i) ∧ ∀ r, 1 - ξ (own r) / L r ≤ inner ℝ w (v r)
    let Obj : ℝ → E → (Fin n → ℝ) → ℝ := fun c w ξ => 1 / 2 * ‖w‖ ^ 2 + c / n * ∑ i, ξ i
    (∀ w ξ, Feas Δ w ξ ↔ Feas (fun r => η * Δ r) w (fun i => η * ξ i)) ∧
    (∀ w ξ, Obj (C / η) w (fun i => η * ξ i) = Obj C w ξ) ∧
    (∀ w, (∃ ξ, Feas Δ w ξ ∧ ∀ w' ξ', Feas Δ w' ξ' → Obj C w ξ ≤ Obj C w' ξ') ↔
      (∃ ξ, Feas (fun r => η * Δ r) w ξ ∧
        ∀ w' ξ', Feas (fun r => η * Δ r) w' ξ' → Obj (C / η) w ξ ≤ Obj (C / η) w' ξ')) := by
  intro Feas Obj
  have hfeas : ∀ w ξ, Feas Δ w ξ ↔ Feas (fun r => η * Δ r) w (fun i => η * ξ i) := by
    intro w ξ
    simp only [Feas]
    have e : ∀ r, η * ξ (own r) / (η * Δ r) = ξ (own r) / Δ r := fun r => by
      rw [mul_div_mul_left _ _ hη.ne']
    simp_rw [e]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨fun i => mul_nonneg hη.le (h0 i), h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨fun i => (mul_nonneg_iff_of_pos_left hη).1 (h0 i), h1⟩
  have hobj : ∀ w ξ, Obj (C / η) w (fun i => η * ξ i) = Obj C w ξ := by
    intro w ξ; simp only [Obj]; rw [← mul_sum]; field_simp
  -- every slack vector for ηΔ is η times one for Δ
  have hback : ∀ w ξ, Feas (fun r => η * Δ r) w ξ ↔ Feas Δ w (fun i => ξ i / η) := by
    intro w ξ
    have := hfeas w (fun i => ξ i / η)
    have e : (fun i => η * (ξ i / η)) = ξ := funext fun i => by field_simp
    rw [e] at this; exact this.symm
  have hobj' : ∀ w ξ, Obj (C / η) w ξ = Obj C w (fun i => ξ i / η) := by
    intro w ξ
    have := hobj w (fun i => ξ i / η)
    have e : (fun i => η * (ξ i / η)) = ξ := funext fun i => by field_simp
    rw [e] at this; exact this
  refine ⟨hfeas, hobj, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨ξ, hξ, hopt⟩
    refine ⟨fun i => η * ξ i, (hfeas w ξ).1 hξ, fun w' ξ' h' => ?_⟩
    rw [hobj, hobj']
    exact hopt w' _ ((hback w' ξ').1 h')
  · rintro ⟨ξ, hξ, hopt⟩
    refine ⟨fun i => ξ i / η, (hback w ξ).1 hξ, fun w' ξ' h' => ?_⟩
    rw [← hobj', ← hobj]
    exact hopt w' _ ((hfeas w' ξ').1 h')
