-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.padded_error_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:33:45.033134+00:00
-- url     : https://prove2.me/submissions/2338e356-b996-4b4c-b8d9-41ebfea58663

import Mathlib
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.ZLaux
theorem norm_le_of_scalar_sandwich {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} {r : ℝ} (ha : IsSelfAdjoint a) (hr : 0 ≤ r)
    (h1 : algebraMap ℝ A (-r) ≤ a) (h2 : a ≤ algebraMap ℝ A r) : ‖a‖ ≤ r := by
  rw [le_algebraMap_iff_spectrum_le ha] at h2
  rw [algebraMap_le_iff_le_spectrum ha] at h1
  by_cases hnt : Nontrivial A
  · rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum ha with h | h
    · exact h2 _ h
    · have := h1 _ h; linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim a 0, norm_zero]; exact hr
theorem padded_error_norm {N k : ℕ} (U : Matrix (Fin N) (Fin k) ℂ) (hU : Uᴴ * U = 1)
    (ξ : Matrix (Fin k) (Fin k) ℂ) (hξ : ξ.IsHermitian) :
    ‖U * ξ * Uᴴ - ((‖ξ‖ : ℂ)) • (1 - U * Uᴴ)‖ ≤ ‖ξ‖ := by
  set r : ℝ := ‖ξ‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hξs : IsSelfAdjoint ξ := hξ
  have hup : ξ ≤ algebraMap ℝ _ r := hξs.le_algebraMap_norm_self
  have hlo : -(algebraMap ℝ _ r) ≤ ξ := hξs.neg_algebraMap_norm_le_self
  have hal : ∀ {n : ℕ} (s : ℝ), algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) s = ((s : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    intro n s
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j; simp [Matrix.smul_apply]
  rw [hal r] at hup hlo
  have A1 : (U * ((r : ℂ) • 1 - ξ) * Uᴴ).PosSemidef :=
    (Matrix.le_iff.1 hup).mul_mul_conjTranspose_same U
  have A2 : (U * (ξ - -((r : ℂ) • 1)) * Uᴴ).PosSemidef :=
    (Matrix.le_iff.1 hlo).mul_mul_conjTranspose_same U
  set P := U * Uᴴ with hP
  have hPP : P * P = P := by
    rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]
  have hPH : Pᴴ = P := by rw [hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQ : (1 - P).PosSemidef := by
    have : (1 - P) = (1 - P)ᴴ * (1 - P) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hPP]
      abel
    rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _
  set X := U * ξ * Uᴴ - ((r : ℂ)) • (1 - P) with hX
  have e1 : U * ((r : ℂ) • 1 - ξ) * Uᴴ = (r : ℂ) • P - U * ξ * Uᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have e2 : U * (ξ - -((r : ℂ) • 1)) * Uᴴ = U * ξ * Uᴴ + (r : ℂ) • P := by
    rw [sub_neg_eq_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
  rw [e1] at A1
  rw [e2] at A2
  have hr2 : (0 : ℂ) ≤ ((2 * r : ℝ) : ℂ) := by exact_mod_cast (by linarith : (0 : ℝ) ≤ 2 * r)
  have hupX : X ≤ algebraMap ℝ _ r := by
    rw [hal r, Matrix.le_iff]
    have : (r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - X =
        ((r : ℂ) • P - U * ξ * Uᴴ) + ((2 * r : ℝ) : ℂ) • (1 - P) := by
      rw [hX]; push_cast
      simp only [smul_sub, mul_smul, two_smul]
      abel
    rw [this]
    exact A1.add (hQ.smul hr2)
  have hloX : algebraMap ℝ _ (-r) ≤ X := by
    rw [hal (-r), Matrix.le_iff]
    have : X - ((-r : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) = U * ξ * Uᴴ + (r : ℂ) • P := by
      rw [hX]; push_cast
      simp only [smul_sub, neg_smul]
      abel
    rw [this]; exact A2
  have hXs : IsSelfAdjoint X := by
    have hsa : IsSelfAdjoint (U * ξ * Uᴴ) := by
      show star (U * ξ * Uᴴ) = U * ξ * Uᴴ
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hξ.eq, Matrix.mul_assoc]
    have hq : IsSelfAdjoint ((r : ℂ) • (1 - P)) := by
      refine IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) ?_
      exact hQ.isHermitian
    exact hsa.sub hq
  exact norm_le_of_scalar_sandwich hXs hr0 hloX hupX
end QuantumOnePCA369.PauliPCA.ZLaux
theorem solution :
    ∀ {N k : ℕ} (U : Matrix (Fin N) (Fin k) ℂ), Uᴴ * U = 1 → ∀ (ξ : Matrix (Fin k) (Fin k) ℂ), ξ.IsHermitian → ‖U * ξ * Uᴴ - ((‖ξ‖ : ℂ)) • (1 - U * Uᴴ)‖ ≤ ‖ξ‖ := by
  intro N k U hU ξ hξ
  exact QuantumOnePCA369.PauliPCA.ZLaux.padded_error_norm U hU ξ hξ
