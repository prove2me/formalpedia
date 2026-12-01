-- Prove2me | solution 1 for BvH16.opNorm_pow_le_trace_pow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:01:54.7209+00:00
-- url     : https://prove2.me/submissions/521aa0d7-a385-47a3-9c48-1a6f4ffcc0a0

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm

open scoped Matrix Matrix.Norms.L2Operator
open HighDimProb.RandomMatrices

namespace BvH16.TraceNorm

lemma opN_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : matrixOpNorm A = ‖A‖ := rfl

lemma trace_conj {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℝ)) (X : Matrix (Fin n) (Fin n) ℝ) :
    ((U : Matrix (Fin n) (Fin n) ℝ) * X * star (U : Matrix (Fin n) (Fin n) ℝ)).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Unitary.star_mul_self_of_mem U.2, one_mul]

theorem main (n p : ℕ) (hp : 1 ≤ p) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    matrixOpNorm A ^ (2 * p) ≤ (A ^ (2 * p)).trace ∧
      (A ^ (2 * p)).trace ≤ n * matrixOpNorm A ^ (2 * p) := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  set U := hH.eigenvectorUnitary
  set lam := hH.eigenvalues
  have hspec := hH.spectral_theorem
  have hlam : (RCLike.ofReal ∘ lam : Fin n → ℝ) = lam := by
    funext i; simp
  rw [hlam] at hspec
  -- trace of the power
  have htr : (A ^ (2 * p)).trace = ∑ i, lam i ^ (2 * p) := by
    rw [hspec, ← map_pow, Unitary.conjStarAlgAut_apply, trace_conj, Matrix.diagonal_pow,
      Matrix.trace_diagonal]
    rfl
  -- norm
  have hnorm : matrixOpNorm A = ‖lam‖ := by
    rw [opN_eq, hspec, Unitary.conjStarAlgAut_apply, mul_assoc]
    have h1 := CStarRing.norm_coe_unitary_mul (E := Matrix (Fin n) (Fin n) ℝ) hH.eigenvectorUnitary
      (Matrix.diagonal lam * star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))
    have h2 := CStarRing.norm_mul_coe_unitary (E := Matrix (Fin n) (Fin n) ℝ)
      (Matrix.diagonal lam) (star hH.eigenvectorUnitary)
    rw [Unitary.coe_star] at h2
    rw [h1, h2, Matrix.l2_opNorm_diagonal]
  have hev : ∀ i, lam i ^ (2 * p) = |lam i| ^ (2 * p) := by
    intro i; rw [pow_mul, pow_mul, sq_abs]
  rw [htr, hnorm]
  constructor
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : ‖lam‖ = 0 := by simp [Subsingleton.elim lam 0]
      rw [this, zero_pow (by omega)]; simp
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup _ hne (fun i => ‖lam i‖₊)
      have hnormeq : ‖lam‖ = |lam i0| := by
        rw [Pi.norm_def, hi0]; simp [Real.norm_eq_abs]
      rw [hnormeq, ← hev i0]
      exact Finset.single_le_sum (f := fun i => lam i ^ (2 * p))
        (fun i _ => by rw [hev i]; positivity) (Finset.mem_univ i0)
  · calc ∑ i, lam i ^ (2 * p) ≤ ∑ _i : Fin n, ‖lam‖ ^ (2 * p) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hev i]
          exact pow_le_pow_left₀ (abs_nonneg _) (by
            have := norm_le_pi_norm lam i; rwa [Real.norm_eq_abs] at this) _
      _ = n * ‖lam‖ ^ (2 * p) := by simp

end BvH16.TraceNorm

theorem solution (n p : ℕ) (hp : 1 ≤ p) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) :
    matrixOpNorm A ^ (2 * p) ≤ (A ^ (2 * p)).trace ∧
      (A ^ (2 * p)).trace ≤ n * matrixOpNorm A ^ (2 * p) :=
  BvH16.TraceNorm.main n p hp A hA
