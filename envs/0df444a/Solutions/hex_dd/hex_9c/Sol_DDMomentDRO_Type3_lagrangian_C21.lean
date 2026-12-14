-- Prove2me | solution 1 for DDMomentDRO.Type3.lagrangian_C21
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:49:17.188605+00:00
-- url     : https://prove2.me/submissions/1c605101-7f39-4fbc-b4a1-8b579a86d3f1

import Mathlib
import Definitions.hex_05.hex_16.Def_DDMomentDRO_Type3_Setting

open DDMomentDRO.Type3

open Matrix

/-- The trace of a block matrix is the sum of the traces of its diagonal blocks. -/
private theorem lagrC21_trace_fromBlocks {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂]

/-- The trace of a `1 × 1` matrix is its only entry. -/
private theorem lagrC21_trace_unit (M : Matrix Unit Unit ℝ) : M.trace = M () () := by
  simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Finset.sum_singleton,
    PUnit.default_eq_unit]

/-- The Frobenius product is subtractive in its first argument. -/
private theorem lagrC21_frob_sub {n : Type*} [Fintype n] (A B C : Matrix n n ℝ) :
    frob (A - B) C = frob A C - frob B C := by
  unfold frob
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]

/-- The Frobenius product is homogeneous in its first argument. -/
private theorem lagrC21_frob_smul {n : Type*} [Fintype n] (c : ℝ) (A C : Matrix n n ℝ) :
    frob (c • A) C = c * frob A C := by
  unfold frob
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- The Frobenius product commutes with finite sums in its first argument. -/
private theorem lagrC21_frob_sum {n : Type*} [Fintype n] {ι : Type*} (t : Finset ι)
    (A : ι → Matrix n n ℝ) (C : Matrix n n ℝ) :
    frob (∑ i ∈ t, A i) C = ∑ i ∈ t, frob (A i) C := by
  unfold frob
  rw [Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum]

/-- The Frobenius product of two bordered matrices `(A v; vᵀ D)` and `(A' w; wᵀ D')` with
`1 × 1` corners `D`, `D'`. -/
private theorem lagrC21_frob_bordered {J : ℕ} (A A' : Matrix (Fin J) (Fin J) ℝ)
    (v w : Fin J → ℝ) (D D' : Matrix Unit Unit ℝ) :
    frob (Matrix.fromBlocks A (replicateCol Unit v) (replicateRow Unit v) D)
        (Matrix.fromBlocks A' (replicateCol Unit w) (replicateRow Unit w) D')
      = frob A A' + 2 * (v ⬝ᵥ w) + D () () * D' () () := by
  -- The product of the two `1 × 1` corners.
  have hcorner : (Dᵀ * D') () () = D () () * D' () () := by
    rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Matrix.transpose_apply]
  unfold frob
  -- Transpose and multiply blockwise, then take the trace of the two diagonal blocks.
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, lagrC21_trace_fromBlocks,
    Matrix.transpose_replicateRow, Matrix.transpose_replicateCol, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_replicateCol_mul_replicateRow, lagrC21_trace_unit,
    lagrC21_trace_unit, Matrix.replicateRow_mul_replicateCol_apply, hcorner]
  ring

/-- The Frobenius product of `block2 A v c` and `block2 z₁ z₂ z₃`. -/
private theorem lagrC21_frob_block2 {J : ℕ} (A z1 : Matrix (Fin J) (Fin J) ℝ)
    (v z2 : Fin J → ℝ) (c z3 : ℝ) :
    frob (block2 A v c) (block2 z1 z2 z3) = frob A z1 + 2 * (v ⬝ᵥ z2) + c * z3 :=
  lagrC21_frob_bordered A z1 v z2 (fun _ _ => c) (fun _ _ => z3)

theorem solution {I J K : ℕ} (Qn : (Fin I → ℝ) → Fin K → ℝ) (ξ : Fin K → Fin J → ℝ)
    (μ : (Fin I → ℝ) → Fin J → ℝ) (Sig : (Fin I → ℝ) → Matrix (Fin J) (Fin J) ℝ)
    (γ η : ℝ) (x : Fin I → ℝ) (p : Fin K → ℝ) (τ : Fin J → ℝ) (s : ℝ) (u : Fin J → ℝ)
    (z1 : Matrix (Fin J) (Fin J) ℝ) (z2 : Fin J → ℝ) (z3 : ℝ)
    (Y : Matrix (Fin J) (Fin J) ℝ) :
    lagr Qn ξ μ Sig γ η x p τ s u z1 z2 z3 Y =
      ∑ k, p k * (Qn x k - s - u ⬝ᵥ ξ k - frob (outerDev ξ μ x k) Y)
        + τ ⬝ᵥ (u + 2 • z2) + s + frob (Sig x) z1 - μ x ⬝ᵥ (2 • z2) + γ * z3
        + η * frob (Sig x) Y := by
  -- The multiplier term of the mean constraint.
  have hmean : u ⬝ᵥ (τ - meanVec ξ p) = τ ⬝ᵥ u - ∑ k, p k * (u ⬝ᵥ ξ k) := by
    unfold meanVec
    rw [dotProduct_sub, dotProduct_sum, dotProduct_comm u τ]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [dotProduct_smul, smul_eq_mul]
  -- The multiplier term of the bordered linear matrix inequality.
  have hblock : frob (block2 (Sig x) (τ - μ x) γ) (block2 z1 z2 z3)
      = frob (Sig x) z1 + 2 * (τ ⬝ᵥ z2 - μ x ⬝ᵥ z2) + γ * z3 := by
    rw [lagrC21_frob_block2, sub_dotProduct]
  -- The multiplier term of the second-moment constraint.
  have hmoment : frob (η • Sig x - secondMoment ξ μ x p) Y
      = η * frob (Sig x) Y - ∑ k, p k * frob (outerDev ξ μ x k) Y := by
    unfold secondMoment
    rw [lagrC21_frob_sub, lagrC21_frob_smul, lagrC21_frob_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [lagrC21_frob_smul]
  -- The coefficient of each `p k` on the right-hand side, summed over `k`.
  have hsum : ∑ k, p k * (Qn x k - s - u ⬝ᵥ ξ k - frob (outerDev ξ μ x k) Y)
      = ∑ k, p k * Qn x k - s * ∑ k, p k - ∑ k, p k * (u ⬝ᵥ ξ k)
        - ∑ k, p k * frob (outerDev ξ μ x k) Y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  -- The two dot products against `2 • z₂`.
  have htau : τ ⬝ᵥ (u + 2 • z2) = τ ⬝ᵥ u + 2 * (τ ⬝ᵥ z2) := by
    rw [two_nsmul, dotProduct_add, dotProduct_add]
    ring
  have hmu : μ x ⬝ᵥ (2 • z2) = 2 * (μ x ⬝ᵥ z2) := by
    rw [two_nsmul, dotProduct_add]
    ring
  -- Substitute everything; what is left is an identity in a commutative ring.
  unfold lagr
  rw [hmean, hblock, hmoment, hsum, htau, hmu]
  ring
