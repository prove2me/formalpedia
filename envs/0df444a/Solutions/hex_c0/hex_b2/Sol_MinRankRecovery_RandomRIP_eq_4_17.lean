-- Prove2me | solution 1 for MinRankRecovery.RandomRIP.eq_4_17
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:07:53.593704+00:00
-- url     : https://prove2.me/submissions/9c8566d6-dbbc-427a-a45d-2e66fce25c71

import Mathlib
import Definitions.hex_77.hex_1a.Def_MinRankRecovery_RandomRIP_SubspaceDist

open MinRankRecovery.RandomRIP

namespace MRR417

variable {m n : ℕ}

def col (x : EuclideanSpace ℝ (Fin m × Fin n)) (j : Fin n) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => x (i, j)

def row (x : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => x (i, j)

noncomputable def L (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m × Fin n)) : EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 fun p => A (col x p.2) p.1

noncomputable def R (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m × Fin n)) : EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 fun p => B (row x p.1) p.2

lemma inner_eq_sum_col (a b : EuclideanSpace ℝ (Fin m × Fin n)) :
    inner ℝ a b = ∑ j, inner ℝ (col a j) (col b j) := by
  simp [PiLp.inner_apply, col, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma inner_eq_sum_row (a b : EuclideanSpace ℝ (Fin m × Fin n)) :
    inner ℝ a b = ∑ i, inner ℝ (row a i) (row b i) := by
  simp [PiLp.inner_apply, row, Fintype.sum_prod_type]

lemma norm_sq_col (a : EuclideanSpace ℝ (Fin m × Fin n)) : ‖a‖ ^ 2 = ∑ j, ‖col a j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_col]
  simp

lemma norm_sq_row (a : EuclideanSpace ℝ (Fin m × Fin n)) : ‖a‖ ^ 2 = ∑ i, ‖row a i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_row]
  simp

lemma col_L (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m × Fin n)) (j : Fin n) : col (L A x) j = A (col x j) := by
  ext i; simp [col, L]

lemma row_R (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) : row (R B x) i = B (row x i) := by
  ext j; simp [row, R]

lemma norm_L_le (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m × Fin n)) : ‖L A x‖ ≤ ‖A‖ * ‖x‖ := by
  have h : ‖L A x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [norm_sq_col, mul_pow, norm_sq_col, Finset.mul_sum]
    gcongr with j
    rw [col_L, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

lemma norm_R_le (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m × Fin n)) : ‖R B x‖ ≤ ‖B‖ * ‖x‖ := by
  have h : ‖R B x‖ ^ 2 ≤ (‖B‖ * ‖x‖) ^ 2 := by
    rw [norm_sq_row, mul_pow, norm_sq_row, Finset.mul_sum]
    gcongr with i
    rw [row_R, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

lemma L_sub_right (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (a b : EuclideanSpace ℝ (Fin m × Fin n)) : L A (a - b) = L A a - L A b := by
  have h : ∀ j, col (a - b) j = col a j - col b j := fun j => by ext i; simp [col]
  ext p; simp only [L, h, map_sub]; simp

lemma L_sub (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m × Fin n)) : L (A - B) x = L A x - L B x := by
  ext p; simp [L]

lemma R_sub (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m × Fin n)) : R (A - B) x = R A x - R B x := by
  ext p; simp [R]

lemma apply_expand {k : ℕ} (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    A v i = ∑ l, v l * A (EuclideanSpace.single l 1) i := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr v]
  simp [map_sum, map_smul]

lemma row_L (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) :
    row (L A z) i = ∑ k, A (EuclideanSpace.single k 1) i • row z k := by
  ext j
  have h := apply_expand A (col z j) i
  simp only [row, L, PiLp.toLp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [h]
  simp [col, mul_comm]

lemma proj_eq (V : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin m × Fin n)) :
    (sigmaSub V W).starProjection x = L V.starProjection (R W.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine ⟨fun j => ?_, fun i => ?_⟩
    · have := col_L V.starProjection (R W.starProjection x) j
      simp only [col] at this
      rw [this]; exact V.starProjection_apply_mem _
    · have := row_L V.starProjection (R W.starProjection x) i
      simp only [row] at this
      rw [this]
      refine W.sum_mem fun k _ => W.smul_mem _ ?_
      have := row_R W.starProjection x k
      simp only [row] at this
      rw [this]; exact W.starProjection_apply_mem _
  · intro u hu
    have h1 : inner ℝ (x - R W.starProjection x) u = 0 := by
      rw [inner_eq_sum_row]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : row (x - R W.starProjection x) i = row x i - W.starProjection (row x i) := by
        rw [← row_R]; ext j; simp [row]
      rw [this]
      exact Submodule.inner_left_of_mem_orthogonal (hu.2 i)
        (W.sub_starProjection_mem_orthogonal _)
    have h2 : ∀ z, inner ℝ (z - L V.starProjection z) u = 0 := by
      intro z
      rw [inner_eq_sum_col]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : col (z - L V.starProjection z) j = col z j - V.starProjection (col z j) := by
        rw [← col_L]; ext i; simp [col]
      rw [this]
      exact Submodule.inner_left_of_mem_orthogonal (hu.1 j)
        (V.sub_starProjection_mem_orthogonal _)
    have := h2 (R W.starProjection x)
    have e : x - L V.starProjection (R W.starProjection x) =
        (x - R W.starProjection x) + (R W.starProjection x - L V.starProjection (R W.starProjection x)) := by
      abel
    rw [e, inner_add_left, h1, this, add_zero]

end MRR417

open MRR417 in
theorem solution {m n : ℕ} (V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    projDist (sigmaSub V₁ W₁) (sigmaSub V₂ W₂) ≤ projDist V₁ V₂ + projDist W₁ W₂ := by
  unfold projDist
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [ContinuousLinearMap.sub_apply, proj_eq, proj_eq]
  have e : L V₁.starProjection (R W₁.starProjection x) - L V₂.starProjection (R W₂.starProjection x)
      = L (V₁.starProjection - V₂.starProjection) (R W₁.starProjection x)
        + L V₂.starProjection (R (W₁.starProjection - W₂.starProjection) x) := by
    rw [L_sub, R_sub]
    have : L V₂.starProjection (R W₁.starProjection x - R W₂.starProjection x)
        = L V₂.starProjection (R W₁.starProjection x) - L V₂.starProjection (R W₂.starProjection x) := by
      exact L_sub_right _ _ _
    rw [this]; abel
  rw [e]
  calc _ ≤ ‖L (V₁.starProjection - V₂.starProjection) (R W₁.starProjection x)‖
        + ‖L V₂.starProjection (R (W₁.starProjection - W₂.starProjection) x)‖ := norm_add_le _ _
    _ ≤ ‖V₁.starProjection - V₂.starProjection‖ * (‖W₁.starProjection‖ * ‖x‖)
        + ‖V₂.starProjection‖ * (‖W₁.starProjection - W₂.starProjection‖ * ‖x‖) := by
      gcongr
      · exact (norm_L_le _ _).trans (by gcongr; exact norm_R_le _ _)
      · exact (norm_L_le _ _).trans (by gcongr; exact norm_R_le _ _)
    _ ≤ ‖V₁.starProjection - V₂.starProjection‖ * (1 * ‖x‖)
        + 1 * (‖W₁.starProjection - W₂.starProjection‖ * ‖x‖) := by
      gcongr
      · exact Submodule.starProjection_norm_le _
      · exact Submodule.starProjection_norm_le _
    _ = _ := by ring
