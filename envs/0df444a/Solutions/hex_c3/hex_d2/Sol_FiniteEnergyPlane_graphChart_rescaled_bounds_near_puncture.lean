-- Prove2me | solution 1 for FiniteEnergyPlane.graphChart_rescaled_bounds_near_puncture
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T19:49:42.640755+00:00
-- url     : https://prove2.me/submissions/84c8fd6c-32a3-4ed2-bb76-1635bda53693

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Theorems.hex_ff.hex_c8.Thm_FiniteEnergyPlane_graphChart_cylEndAt_bounds
import Theorems.hex_1b.hex_7d.Thm_FiniteEnergyPlane_cylWeight_bounds_near_puncture
import Theorems.hex_0a.hex_d9.Thm_FiniteEnergyPlane_rescaled_chart_bounds_of_cylEndAt_bounds



/-! # B `graphChart_rescaled_bounds_near_puncture` c3d280b4: glue over HC, W, CV. -/

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

namespace KBB

theorem b_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ ε > 0, ∃ r > 0, ∀ n : ℕ, ∃ C : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      z ∉ (Γ₀ : Set ℂ) ∧ ‖fderiv ℝ (cylWeight Γ₀) z‖ ≤ C ∧ ∀ b ∈ ball (0 : ℂ) r,
        ContDiffAt ℝ ∞ (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b) ∧
        (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b)‖ ≤ C) ∧
        C⁻¹ ≤ ‖‖Φ (z, 0)‖⁻¹ • Φ (z, b)‖ ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b) v‖ := by
  obtain ⟨S, r, hr, hHC⟩ := graphChart_cylEndAt_bounds H hH e ρ Γ₀ u₀ hΓ c Φ hΦ w₀ hw₀
  obtain ⟨ε₁, hε₁, K, hK, hW⟩ := cylWeight_bounds_near_puncture Γ₀ w₀ hw₀
  obtain ⟨ε₂, hε₂, hCV⟩ := rescaled_chart_bounds_of_cylEndAt_bounds Φ (cylWeight Γ₀) w₀ S r hr
    (fun n => by
      obtain ⟨C, hC⟩ := hHC n
      exact ⟨C, fun s hs t b hb => (hC s hs t b hb).2⟩)
    ε₁ K hε₁ hK (fun z h0 h1 => ⟨(hW z h0 h1).2.1, (hW z h0 h1).2.2.1⟩)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, r, hr, fun n => ?_⟩
  obtain ⟨C, hC⟩ := hCV n
  refine ⟨max C K, fun z h0 hz => ?_⟩
  have hz₁ : ‖z - w₀‖ < ε₁ := hz.trans_le (min_le_left _ _)
  have hz₂ : ‖z - w₀‖ < ε₂ := hz.trans_le (min_le_right _ _)
  obtain ⟨hzΓ, -, -, hDw⟩ := hW z h0 hz₁
  refine ⟨hzΓ, hDw.trans (le_max_right _ _), fun b hb => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hC z h0 hz₂ b hb
  have hCpos : 0 < C := by
    have := h4 (1, 0)
    by_contra hneg
    push Not at hneg
    have : C * ‖fderiv ℝ (fun q : ℂ × ℂ =>
        ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b) (1, 0)‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (norm_nonneg _)
    have h1n : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp
    linarith
  refine ⟨h1, fun k hk => (h2 k hk).trans (le_max_left _ _), ?_, fun v => ?_⟩
  · exact (inv_anti₀ hCpos (le_max_left _ _)).trans h3
  · exact (h4 v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end KBB

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set
open scoped ContDiff

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ ε > 0, ∃ r > 0, ∀ n : ℕ, ∃ C : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      z ∉ (Γ₀ : Set ℂ) ∧ ‖fderiv ℝ (cylWeight Γ₀) z‖ ≤ C ∧ ∀ b ∈ ball (0 : ℂ) r,
        ContDiffAt ℝ ∞ (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b) ∧
        (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b)‖ ≤ C) ∧
        C⁻¹ ≤ ‖‖Φ (z, 0)‖⁻¹ • Φ (z, b)‖ ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun q : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2)) (0, b) v‖ :=
  KBB.b_aux H hH e ρ Γ₀ u₀ hΓ c Φ hΦ w₀ hw₀
