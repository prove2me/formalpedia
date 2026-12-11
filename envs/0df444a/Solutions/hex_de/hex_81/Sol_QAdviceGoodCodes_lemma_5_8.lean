-- Prove2me | solution 1 for QAdviceGoodCodes.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:40:19.055739+00:00
-- url     : https://prove2.me/submissions/cd2d8fcb-9a5d-4f88-b422-be513f607861

import Mathlib

set_option autoImplicit false

theorem solution {ι : Type} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) (ε : ℝ) (hψ : ‖ψ‖ = 1)
    (hε : ‖ψ - φ‖ ≤ ε) (hε1 : ε < 1) :
    ‖ψ - ((‖φ‖ : ℂ)⁻¹ • φ)‖ ≤ 2 * ε := by
  have h1 : 1 - ε ≤ ‖φ‖ := by
    have := norm_sub_norm_le ψ φ
    rw [hψ] at this
    linarith
  have hpos : 0 < ‖φ‖ := by linarith
  have h2 : ‖φ - ((‖φ‖ : ℂ)⁻¹ • φ)‖ = |‖φ‖ - 1| := by
    have : φ - ((‖φ‖ : ℂ)⁻¹ • φ) = (1 - (‖φ‖ : ℂ)⁻¹) • φ := by
      rw [sub_smul, one_smul]
    rw [this, norm_smul]
    have hne : (‖φ‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have : (1 - (‖φ‖ : ℂ)⁻¹) = (((1 - ‖φ‖⁻¹ : ℝ)) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    have : |1 - ‖φ‖⁻¹| * ‖φ‖ = |‖φ‖ - 1| := by
      rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
      congr 1
      field_simp
    exact this
  have h3 : |‖φ‖ - 1| ≤ ε := by
    have := abs_norm_sub_norm_le φ ψ
    rw [hψ, norm_sub_rev] at this
    exact this.trans hε
  calc ‖ψ - ((‖φ‖ : ℂ)⁻¹ • φ)‖ = ‖(ψ - φ) + (φ - ((‖φ‖ : ℂ)⁻¹ • φ))‖ := by congr 1; abel
    _ ≤ ‖ψ - φ‖ + ‖φ - ((‖φ‖ : ℂ)⁻¹ • φ)‖ := norm_add_le _ _
    _ ≤ 2 * ε := by rw [h2]; linarith
