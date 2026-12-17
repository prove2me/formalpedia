-- Prove2me | solution 1 for RealQT.proposition_A_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:37:11.479852+00:00
-- url     : https://prove2.me/submissions/89a4e378-1b39-4fd7-b6ec-4358b2403596

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_60.hex_39.Def_RealQT_rprod
import Theorems.hex_7b.hex_cd.Thm_RealQT_proposition_B_3
import Theorems.hex_13.hex_b1.Thm_RealQT_corollary_B_6

open scoped Kronecker Matrix ComplexOrder

open RealQT

/-! ### Kronecker-product helpers -/

private lemma neg_kron {α β γ δ : Type*} (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j
  simp [Matrix.kroneckerMap_apply]

private lemma kron_neg {α β γ δ : Type*} (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j
  simp [Matrix.kroneckerMap_apply]

private lemma kron_sub {α β γ δ : Type*} (A : Matrix α β ℝ) (B C : Matrix γ δ ℝ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j
  simp [Matrix.kroneckerMap_apply, mul_sub]

private lemma kron_one_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix α α ℝ) (C : Matrix β β ℝ) :
    (A ⊗ₖ (1 : Matrix β β ℝ)) * (B ⊗ₖ C) = (A * B) ⊗ₖ C := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

private lemma mul_kron_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix α α ℝ) (C : Matrix β β ℝ) :
    (B ⊗ₖ C) * (A ⊗ₖ (1 : Matrix β β ℝ)) = (B * A) ⊗ₖ C := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

private lemma neg_submatrix' {α β : Type*} (A : Matrix α α ℝ) (f g : β → α) :
    -(A.submatrix f g) = (-A).submatrix f g := by
  ext i j
  simp

/-- Real and imaginary parts of a Kronecker product. -/
private lemma map_re_kron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (A ⊗ₖ B).map Complex.re =
      A.map Complex.re ⊗ₖ B.map Complex.re - A.map Complex.im ⊗ₖ B.map Complex.im := by
  ext i j
  simp [Matrix.kroneckerMap_apply, Complex.mul_re]

private lemma map_im_kron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (A ⊗ₖ B).map Complex.im =
      A.map Complex.re ⊗ₖ B.map Complex.im + A.map Complex.im ⊗ₖ B.map Complex.re := by
  ext i j
  simp [Matrix.kroneckerMap_apply, Complex.mul_im]

theorem solution (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) :
    nGamma (j + k) (A ⊗ₖ B) = rprod (nGamma j A) (nGamma k B) := by
  obtain ⟨⟨hIj2, hJj2, hJIj, hIJj⟩, -⟩ := proposition_B_3 j hj
  obtain ⟨⟨hIk2, hJk2, hJIk, hIJk⟩, -⟩ := proposition_B_3 k hk
  have hIIj : Ibar j * Ibar j = Ibar j := hIj2.symm
  have hIJj' : Ibar j * Jbar j = Jbar j := hIJj.symm
  have hJIj' : Jbar j * Ibar j = Jbar j := hJIj.symm
  have hJJj : Jbar j * Jbar j = -Ibar j := by rw [hJj2, neg_neg]
  have hIIk : Ibar k * Ibar k = Ibar k := hIk2.symm
  have hIJk' : Ibar k * Jbar k = Jbar k := hIJk.symm
  have hJIk' : Jbar k * Ibar k = Jbar k := hJIk.symm
  have hJJk : Jbar k * Jbar k = -Ibar k := by rw [hJk2, neg_neg]
  obtain ⟨hIbar, hJbar⟩ := corollary_B_6 j k hj hk
  -- the four sandwiches `Ī⁽ʲ⁺ᵏ⁾ (X ⊗ Y) Ī⁽ʲ⁺ᵏ⁾`
  have s1 : Ibar (j + k) * Matrix.reindex (phaseAppend j k) (phaseAppend j k) (Ibar j ⊗ₖ Ibar k) *
      Ibar (j + k) = Ibar (j + k) := by
    rw [hIbar]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      ← Matrix.mul_kronecker_mul, hIIj, hIJj', hJIj', hJJj, hIIk, hIJk', hJIk', hJJk,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_kron, kron_neg]
    module
  have s2 : Ibar (j + k) * Matrix.reindex (phaseAppend j k) (phaseAppend j k) (Ibar j ⊗ₖ Jbar k) *
      Ibar (j + k) = Jbar (j + k) := by
    rw [hIbar, hJbar]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      ← Matrix.mul_kronecker_mul, hIIj, hIJj', hJIj', hJJj, hIIk, hIJk', hJIk', hJJk,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_kron, kron_neg]
    module
  have s3 : Ibar (j + k) * Matrix.reindex (phaseAppend j k) (phaseAppend j k) (Jbar j ⊗ₖ Ibar k) *
      Ibar (j + k) = Jbar (j + k) := by
    rw [hIbar, hJbar]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      ← Matrix.mul_kronecker_mul, hIIj, hIJj', hJIj', hJJj, hIIk, hIJk', hJIk', hJJk,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_kron, kron_neg]
    module
  have s4 : Ibar (j + k) * Matrix.reindex (phaseAppend j k) (phaseAppend j k) (Jbar j ⊗ₖ Jbar k) *
      Ibar (j + k) = -Ibar (j + k) := by
    rw [hIbar]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [neg_submatrix']
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      ← Matrix.mul_kronecker_mul, hIIj, hIJj', hJIj', hJJj, hIIk, hIJk', hJIk', hJJk,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_kron, kron_neg]
    module
  -- expansion of the phase-left Kronecker product
  have hkron : kronPL (nGamma j A) (nGamma k B) =
      Matrix.reindex (phaseAppend j k) (phaseAppend j k) (Ibar j ⊗ₖ Ibar k) ⊗ₖ
          (A.map Complex.re ⊗ₖ B.map Complex.re) +
        Matrix.reindex (phaseAppend j k) (phaseAppend j k) (Ibar j ⊗ₖ Jbar k) ⊗ₖ
          (A.map Complex.re ⊗ₖ B.map Complex.im) +
        Matrix.reindex (phaseAppend j k) (phaseAppend j k) (Jbar j ⊗ₖ Ibar k) ⊗ₖ
          (A.map Complex.im ⊗ₖ B.map Complex.re) +
        Matrix.reindex (phaseAppend j k) (phaseAppend j k) (Jbar j ⊗ₖ Jbar k) ⊗ₖ
          (A.map Complex.im ⊗ₖ B.map Complex.im) := by
    ext ⟨p, a, b⟩ ⟨q, a', b'⟩
    simp [kronPL, plEquiv, nGamma, Matrix.kroneckerMap_apply, Matrix.reindex_apply]
    ring
  unfold rprod
  rw [hkron]
  simp only [Matrix.mul_add, Matrix.add_mul, kron_one_mul, mul_kron_one, s1, s2, s3, s4]
  unfold nGamma
  rw [map_re_kron, map_im_kron, kron_sub, Matrix.kronecker_add, neg_kron]
  abel
