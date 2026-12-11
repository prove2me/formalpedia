-- Prove2me | solution 1 for AHU.Matrix.lemma_6_5
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:01:30.630947+00:00
-- url     : https://prove2.me/submissions/2255d18d-eedf-40b2-930c-6f8e0894bf3e

import Mathlib
import Definitions.hex_49.hex_ee.Def_AHU_Matrix_schurComplement

set_option autoImplicit false

open Matrix AHU.Matrix

theorem solution {K : Type*} [Field K] {k l : ℕ}
    (A : _root_.Matrix (Fin (k + l)) (Fin (k + l)) K)
    (h11 : (AHU.Matrix.blk11 A).det ≠ 0) (hΔ : (AHU.Matrix.schurComplement A).det ≠ 0) :
    A * AHU.Matrix.assemble ((AHU.Matrix.blk11 A)⁻¹ + (AHU.Matrix.blk11 A)⁻¹ * AHU.Matrix.blk12 A * (AHU.Matrix.schurComplement A)⁻¹ * AHU.Matrix.blk21 A * (AHU.Matrix.blk11 A)⁻¹)
        (-((AHU.Matrix.blk11 A)⁻¹ * AHU.Matrix.blk12 A * (AHU.Matrix.schurComplement A)⁻¹))
        (-((AHU.Matrix.schurComplement A)⁻¹ * AHU.Matrix.blk21 A * (AHU.Matrix.blk11 A)⁻¹))
        (AHU.Matrix.schurComplement A)⁻¹ = 1 ∧
    A⁻¹ = AHU.Matrix.assemble ((AHU.Matrix.blk11 A)⁻¹ + (AHU.Matrix.blk11 A)⁻¹ * AHU.Matrix.blk12 A * (AHU.Matrix.schurComplement A)⁻¹ * AHU.Matrix.blk21 A * (AHU.Matrix.blk11 A)⁻¹)
        (-((AHU.Matrix.blk11 A)⁻¹ * AHU.Matrix.blk12 A * (AHU.Matrix.schurComplement A)⁻¹))
        (-((AHU.Matrix.schurComplement A)⁻¹ * AHU.Matrix.blk21 A * (AHU.Matrix.blk11 A)⁻¹))
        (AHU.Matrix.schurComplement A)⁻¹ := by
  set Δ := schurComplement A with hΔdef
  set A11 := blk11 A with hA11
  set A12 := blk12 A with hA12
  set A21 := blk21 A with hA21
  set A22 := blk22 A with hA22
  set i11 := A11⁻¹ with hi11
  set iΔ := Δ⁻¹ with hiΔ
  have hΔeq : Δ = A22 - A21 * i11 * A12 := rfl
  have hu11 : IsUnit A11.det := isUnit_iff_ne_zero.mpr h11
  have huΔ : IsUnit Δ.det := isUnit_iff_ne_zero.mpr hΔ
  have h11r : A11 * i11 = 1 := mul_nonsing_inv A11 hu11
  have hΔr : Δ * iΔ = 1 := mul_nonsing_inv Δ huΔ
  set X11 : Matrix (Fin k) (Fin k) K := i11 + i11 * A12 * iΔ * A21 * i11 with hX11
  set X12 : Matrix (Fin k) (Fin l) K := -(i11 * A12 * iΔ) with hX12
  set X21 : Matrix (Fin l) (Fin k) K := -(iΔ * A21 * i11) with hX21
  -- Block equations
  have hb11 : A11 * X11 + A12 * X21 = 1 := by
    have e1 : A11 * X11 = 1 + A12 * iΔ * A21 * i11 := by
      rw [hX11, Matrix.mul_add, h11r]
      congr 1
      have e : A11 * (i11 * A12 * iΔ * A21 * i11) = (A11 * i11) * A12 * iΔ * A21 * i11 := by
        simp only [Matrix.mul_assoc]
      rw [e, h11r, Matrix.one_mul]
    have e2 : A12 * X21 = -(A12 * iΔ * A21 * i11) := by
      rw [hX21, Matrix.mul_neg]
      congr 1
      simp only [Matrix.mul_assoc]
    rw [e1, e2]; abel
  have hb12 : A11 * X12 + A12 * iΔ = 0 := by
    have e1 : A11 * X12 = -(A12 * iΔ) := by
      rw [hX12, Matrix.mul_neg]
      congr 1
      have e : A11 * (i11 * A12 * iΔ) = (A11 * i11) * A12 * iΔ := by simp only [Matrix.mul_assoc]
      rw [e, h11r, Matrix.one_mul]
    rw [e1, neg_add_cancel]
  have hA22eq : A22 = Δ + A21 * i11 * A12 := by
    rw [hΔeq]; simp
  have hb21 : A21 * X11 + A22 * X21 = 0 := by
    have e1 : A21 * X11 = A21 * i11 + A21 * i11 * A12 * iΔ * A21 * i11 := by
      rw [hX11, Matrix.mul_add]
      congr 1
      simp only [Matrix.mul_assoc]
    have e2 : A22 * X21 = -(A21 * i11 + A21 * i11 * A12 * iΔ * A21 * i11) := by
      rw [hA22eq, hX21, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_neg]
      have ea : Δ * (iΔ * A21 * i11) = A21 * i11 := by
        have e : Δ * (iΔ * A21 * i11) = (Δ * iΔ) * A21 * i11 := by simp only [Matrix.mul_assoc]
        rw [e, hΔr, Matrix.one_mul]
      have eb : (A21 * i11 * A12) * (iΔ * A21 * i11)
          = A21 * i11 * A12 * iΔ * A21 * i11 := by simp only [Matrix.mul_assoc]
      rw [ea, eb, neg_add]
    rw [e1, e2]; abel
  have hb22 : A21 * X12 + A22 * iΔ = 1 := by
    have e1 : A21 * X12 = -(A21 * i11 * A12 * iΔ) := by
      rw [hX12, Matrix.mul_neg]; congr 1; simp only [Matrix.mul_assoc]
    have e2 : A22 * iΔ = A21 * i11 * A12 * iΔ + 1 := by
      rw [hA22eq, Matrix.add_mul]
      have ea : Δ * iΔ = 1 := hΔr
      rw [ea, add_comm]
    rw [e1, e2]; abel
  -- Reindex transport
  have hpre : (Matrix.reindex finSumFinEquiv finSumFinEquiv).symm A
      = Matrix.fromBlocks A11 A12 A21 A22 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.reindex_apply, finSumFinEquiv, hA11, hA12, hA21, hA22,
        blk11, blk12, blk21, blk22, Matrix.fromBlocks, Matrix.submatrix]
  have hA : A = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A11 A12 A21 A22) := by
    rw [← hpre]; exact ((Matrix.reindex finSumFinEquiv finSumFinEquiv).apply_symm_apply A).symm
  have hXeq : assemble X11 X12 X21 iΔ = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks X11 X12 X21 iΔ) := rfl
  have hprod : A * assemble X11 X12 X21 iΔ = 1 := by
    rw [hA, hXeq, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, hb11, hb12, hb21, hb22, Matrix.fromBlocks_one]
    simp
  refine ⟨hprod, ?_⟩
  exact Matrix.inv_eq_right_inv hprod

