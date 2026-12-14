-- Prove2me | solution 1 for QRepeaterBench.Dephasing.eq_45
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:31:40.172684+00:00
-- url     : https://prove2.me/submissions/d33a1182-672c-46aa-abf9-cc9f34657cc0

import Mathlib
import Definitions.hex_54.hex_ab.Def_QRepeaterBench_Dephasing_Model

open scoped Matrix ENNReal
open QRepeaterBench.Dephasing

theorem w14_QRepeaterBench_Dephasing_eq_45_vn (d : ℕ) [NeZero d] :
    QAlgorithms.vnEntropy (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) = Real.logb 2 (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h1 : ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) = algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) ((d : ℝ)⁻¹) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext a b
    simp [Matrix.one_apply]
  unfold QAlgorithms.vnEntropy
  rw [h1, cfc_algebraMap _ (fun x : ℝ => x * Real.logb 2 x), Algebra.algebraMap_eq_smul_one, Matrix.trace_smul,
    Matrix.trace_one]
  simp only [Fintype.card_fin, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, Real.logb_inv]
  field_simp

theorem w14_QRepeaterBench_Dephasing_eq_45_block (d : ℕ) (i j : Fin d) :
    (QAlgorithms.Papers.Independent.Information100.P54.maximallyEntangledProjector d).submatrix
      (fun a => (i, a)) (fun b => (j, b)) = ((d : ℂ)⁻¹) • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp [QAlgorithms.Papers.Independent.Information100.P54.maximallyEntangledProjector, Matrix.single_apply]

theorem solution (d : ℕ) [NeZero d] (E : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) (hunital : E 1 = 1) (htp : ∀ X, (E X).trace = X.trace) : coherentInfo d ⇑E = reverseCoherentInfo d ⇑E ∧ coherentInfo d ⇑E = Real.logb 2 (d : ℝ) - QAlgorithms.vnEntropy (choi d ⇑E) := by
  have hch : ∀ i k j l, choi d (⇑E) (i, k) (j, l) = ((d : ℂ)⁻¹) * E (Matrix.single i j (1 : ℂ)) k l := by
    intro i k j l
    have : choi d (⇑E) (i, k) (j, l) =
      E ((QAlgorithms.Papers.Independent.Information100.P54.maximallyEntangledProjector d).submatrix
        (fun a => (i, a)) (fun b => (j, b))) k l := rfl
    rw [this, w14_QRepeaterBench_Dephasing_eq_45_block, map_smul]
    rfl
  have hL : QAlgorithms.traceLeft (choi d ⇑E) = ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext k l
    simp only [QAlgorithms.traceLeft, Matrix.of_apply, hch, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1
    have : ∑ a : Fin d, E (Matrix.single a a (1 : ℂ)) = 1 := by
      rw [← map_sum]
      have : ∑ a : Fin d, Matrix.single a a (1 : ℂ) = 1 := by
        ext x y
        simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
        rcases eq_or_ne x y with rfl | h
        · simp
        · have : ∀ z, ¬(z = x ∧ z = y) := by
            rintro z ⟨rfl, rfl⟩; exact h rfl
          simp [this, h]
      rw [this, hunital]
    rw [← this, Matrix.sum_apply]
  have hR : QAlgorithms.traceRight (choi d ⇑E) = ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext j k
    simp only [QAlgorithms.traceRight, Matrix.of_apply, hch, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1
    have := htp (Matrix.single j k (1 : ℂ))
    simp only [Matrix.trace, Matrix.diag_apply] at this
    rw [this]
    simp only [Matrix.single_apply, Matrix.one_apply]
    rcases eq_or_ne j k with rfl | h
    · simp
    · have : ∀ z, ¬(j = z ∧ k = z) := by
        rintro z ⟨rfl, rfl⟩; exact h rfl
      simp [this, h]
  unfold coherentInfo reverseCoherentInfo
  rw [hL, hR, w14_QRepeaterBench_Dephasing_eq_45_vn]
  exact ⟨rfl, rfl⟩
