-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_minor_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:15:46.445623+00:00
-- url     : https://prove2.me/submissions/b6397530-4ed2-4658-8ece-46b41c4829a4

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

theorem solution (A B : Matrix (Fin 2) (Fin 2) ℂ) (s₁ s₂ s₃ : ℂ)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (h₁ : (A - s₁ • B).det = 0) (h₂ : (A - s₂ • B).det = 0) (h₃ : (A - s₃ • B).det = 0) :
    (∃ α β γ : ℂ, ∀ s : ℂ, (A - s • B).det = α + β * s + γ * s ^ 2) ∧
    ∀ s : ℂ, (A - s • B).det = 0 := by
  have hq : ∀ s : ℂ, (A - s • B).det =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0)
        + (-(A 0 0 * B 1 1) - B 0 0 * A 1 1 + A 0 1 * B 1 0 + B 0 1 * A 1 0) * s
        + (B 0 0 * B 1 1 - B 0 1 * B 1 0) * s ^ 2 := by
    intro s
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨_, _, _, hq⟩, ?_⟩
  set α := A 0 0 * A 1 1 - A 0 1 * A 1 0
  set β := -(A 0 0 * B 1 1) - B 0 0 * A 1 1 + A 0 1 * B 1 0 + B 0 1 * A 1 0
  set γ := B 0 0 * B 1 1 - B 0 1 * B 1 0
  rw [hq] at h₁ h₂ h₃
  have e12 : (s₁ - s₂) * (β + γ * (s₁ + s₂)) = 0 := by linear_combination h₁ - h₂
  have e13 : (s₁ - s₃) * (β + γ * (s₁ + s₃)) = 0 := by linear_combination h₁ - h₃
  have f12 : β + γ * (s₁ + s₂) = 0 :=
    (mul_eq_zero.1 e12).resolve_left (sub_ne_zero.2 h12)
  have f13 : β + γ * (s₁ + s₃) = 0 :=
    (mul_eq_zero.1 e13).resolve_left (sub_ne_zero.2 h13)
  have hg : γ = 0 := by
    have : γ * (s₂ - s₃) = 0 := by linear_combination f12 - f13
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h23)
  have hb : β = 0 := by rw [hg] at f12; simpa using f12
  have ha : α = 0 := by rw [hb, hg] at h₁; simpa using h₁
  intro s
  rw [hq, ha, hb, hg]
  ring
