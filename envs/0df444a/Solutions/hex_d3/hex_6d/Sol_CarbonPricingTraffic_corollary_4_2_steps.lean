-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_2_steps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:11.688495+00:00
-- url     : https://prove2.me/submissions/8d1511a4-8b53-4f0e-96ed-e5c89bf862bd

import Mathlib

theorem solution {X : Type} [AddCommGroup X] [Module ℝ X] :
    (∀ (Ψ : X → ℝ) (S : Set X) (κ : ℝ) (x : X), ConvexOn ℝ S Ψ → (0 : X) ∈ S → x ∈ S →
      (∀ s : ℝ, 0 < s → Ψ (s • x) = s ^ κ * Ψ x) → Ψ 0 = 0 → 0 < Ψ x →
      (1 / 2 : ℝ) ^ κ * Ψ x ≤ 1 / 2 * Ψ 0 + 1 / 2 * Ψ x ∧ 1 ≤ κ) ∧
    (∀ (κ gxy gxx gyy Ψx Ψy : ℝ), 1 ≤ κ → gxy ≤ gxx + Ψy - Ψx → gxx = κ * Ψx →
      gyy = κ * Ψy →
      gxy ≤ 1 / κ * gyy + (1 - 1 / κ) * gxx ∧ 0 < 1 / κ ∧ 0 ≤ 1 - 1 / κ ∧ 1 - 1 / κ < 1 ∧
        (1 / κ) / (1 - (1 - 1 / κ)) = 1) := by
  refine ⟨fun Ψ S κ x hconv h0 hx hhom hΨ0 hpos => ?_,
    fun κ gxy gxx gyy Ψx Ψy hκ hle hx hy => ?_⟩
  · have hc := hconv.2 h0 hx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_zero, zero_add, smul_eq_mul] at hc
    rw [hhom (1 / 2) (by norm_num)] at hc
    refine ⟨hc, ?_⟩
    rw [hΨ0, mul_zero, zero_add] at hc
    have h1 : (1 / 2 : ℝ) ^ κ ≤ (1 / 2 : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact le_of_mul_le_mul_right hc hpos
    exact (Real.rpow_le_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)).mp h1
  · have hκp : 0 < κ := by linarith
    have hinv : 1 / κ ≤ 1 := by rw [div_le_one hκp]; exact hκ
    refine ⟨?_, by positivity, by linarith, by
      have : 0 < 1 / κ := by positivity
      linarith, ?_⟩
    · subst hx hy
      have e : 1 / κ * (κ * Ψy) + (1 - 1 / κ) * (κ * Ψx) = κ * Ψx + Ψy - Ψx := by
        field_simp; ring
      rw [e]; exact hle
    · rw [sub_sub_cancel, div_self (by positivity)]
