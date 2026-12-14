-- Prove2me | solution 1 for DDMomentDRO.Type3.lmi_rewrite_C20d
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:30:25.03003+00:00
-- url     : https://prove2.me/submissions/bca37c0a-c750-4f07-9cfd-4b50af8e068f

import Mathlib
import Definitions.hex_05.hex_16.Def_DDMomentDRO_Type3_Setting

open DDMomentDRO.Type3

open Matrix

/-- The quadratic form of a `1 × 1` real matrix `(c)` is `t ↦ c * (t * t)`. -/
private theorem lmiC20d_quadForm_unit (M : Matrix Unit Unit ℝ) (y : Unit → ℝ) :
    star y ⬝ᵥ (M *ᵥ y) = M () () * (y () * y ()) := by
  simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Finset.sum_singleton,
    PUnit.default_eq_unit, Pi.star_apply, star_trivial]
  ring

/-- A `1 × 1` real matrix is positive semidefinite iff its only entry is nonnegative. -/
private theorem lmiC20d_posSemidef_unit_iff (M : Matrix Unit Unit ℝ) :
    M.PosSemidef ↔ 0 ≤ M () () := by
  -- A `1 × 1` real matrix is trivially symmetric.
  have hherm : M.IsHermitian := by
    ext i j
    rfl
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · -- Evaluate the quadratic form at `t = 1`.
    intro h
    have h1 : 0 ≤ M () () * ((1 : ℝ) * 1) := by
      have h2 := h.2 (fun _ => 1)
      rwa [lmiC20d_quadForm_unit] at h2
    rwa [mul_one, mul_one] at h1
  · -- `c * (t * t)` is nonnegative as soon as `c` is.
    intro h
    constructor
    · exact hherm
    · intro y
      rw [lmiC20d_quadForm_unit]
      exact mul_nonneg h (mul_self_nonneg _)

theorem solution {I J : ℕ} (μ : (Fin I → ℝ) → Fin J → ℝ)
    (Sig : (Fin I → ℝ) → Matrix (Fin J) (Fin J) ℝ) (γ : ℝ) (x : Fin I → ℝ)
    (τ : Fin J → ℝ) (hSig : (Sig x).PosDef) :
    (τ - μ x) ⬝ᵥ ((Sig x)⁻¹ *ᵥ (τ - μ x)) ≤ γ ↔
      (block2 (Sig x) (τ - μ x) γ).PosSemidef := by
  -- `Σ(x)` is positive definite, hence invertible.
  have hinv : Invertible (Sig x) := hSig.isUnit.invertible
  -- Over `ℝ` the row `vᵀ` is the conjugate transpose of the column `v`.
  have hrow : replicateRow Unit (τ - μ x) = (replicateCol Unit (τ - μ x))ᴴ := by
    rw [conjTranspose_replicateCol, star_trivial]
  -- Schur complement criterion with respect to the positive definite block `Σ(x)`.
  have hschur : (block2 (Sig x) (τ - μ x) γ).PosSemidef ↔
      (Matrix.of (fun (_ _ : Unit) => γ)
        - (replicateCol Unit (τ - μ x))ᴴ * (Sig x)⁻¹ * replicateCol Unit (τ - μ x)).PosSemidef := by
    unfold block2
    rw [hrow]
    exact Matrix.PosDef.fromBlocks₁₁ _ _ hSig
  -- The Schur complement is the `1 × 1` matrix with entry `γ - vᵀ Σ(x)⁻¹ v`.
  have hentry : (Matrix.of (fun (_ _ : Unit) => γ)
        - (replicateCol Unit (τ - μ x))ᴴ * (Sig x)⁻¹ * replicateCol Unit (τ - μ x)) () ()
      = γ - (τ - μ x) ⬝ᵥ ((Sig x)⁻¹ *ᵥ (τ - μ x)) := by
    rw [Matrix.sub_apply, ← hrow, Matrix.mul_assoc, ← replicateCol_mulVec,
      replicateRow_mul_replicateCol_apply, Matrix.of_apply]
  -- A `1 × 1` matrix is positive semidefinite iff its entry is nonnegative.
  rw [hschur, lmiC20d_posSemidef_unit_iff, hentry, sub_nonneg]
