-- Prove2me | solution 1 for IRLSM.RIP.lemma_6_9
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:30:53.848165+00:00
-- url     : https://prove2.me/submissions/16d25aab-157c-4926-87d0-bdd324fecf3f

import Mathlib
import Definitions.hex_74.hex_04.Def_IRLSM_Convergence_Basic

open HighDimStat.MatrixRank Matrix

/-!
# Lemma 6.9 (Candès–Plan, Lemma 3.3): the cross term of two orthogonal low-rank matrices

For `X`, `Y` with `rank X + rank Y ≤ k` and `⟨X, Y⟩ = 0`, and `0 < δ_k`,
`|⟨S(X), S(Y)⟩| ≤ δ_k ‖X‖_F ‖Y‖_F`.

The proof is the polarisation identity applied to `‖Y‖_F • X ± ‖X‖_F • Y`: both matrices have
rank at most `k` and squared Frobenius norm `2 ‖X‖_F² ‖Y‖_F²`, so the two-sided restricted
isometry bounds for them differ exactly by the cross term.
-/

namespace SolIRLSMLemma69

/-- Subadditivity of the rank along linear combinations:
`rank (a • X + b • Y) ≤ rank X + rank Y`, because the range of `a • X + b • Y` lies in the sum
of the ranges of `X` and `Y`. -/
lemma rank_lincomb_le {n p : ℕ} (X Y : Matrix (Fin n) (Fin p) ℝ) (a b : ℝ) :
    (a • X + b • Y).rank ≤ X.rank + Y.rank := by
  have h : LinearMap.range (a • X + b • Y).mulVecLin ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine Submodule.mem_sup.2 ⟨X.mulVecLin (a • v), ⟨_, rfl⟩, Y.mulVecLin (b • v), ⟨_, rfl⟩, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul]
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- `‖X‖_F² = ∑ᵢⱼ Xᵢⱼ²`. -/
lemma frob_sq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    frobeniusNorm X ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
  unfold frobeniusNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

/-- Linearity of the trace inner product in its second argument. -/
lemma traceInner_lincomb {n p : ℕ} (B X Y : Matrix (Fin n) (Fin p) ℝ) (a b : ℝ) :
    traceInner B (a • X + b • Y) = a * traceInner B X + b * traceInner B Y := by
  unfold traceInner
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `‖aX + bY‖_F² = a² ‖X‖_F² + 2ab ⟨X, Y⟩ + b² ‖Y‖_F²`. -/
lemma frob_sq_lincomb {n p : ℕ} (X Y : Matrix (Fin n) (Fin p) ℝ) (a b : ℝ) :
    frobeniusNorm (a • X + b • Y) ^ 2 =
      a ^ 2 * frobeniusNorm X ^ 2 + 2 * a * b * traceInner X Y + b ^ 2 * frobeniusNorm Y ^ 2 := by
  rw [frob_sq, frob_sq, frob_sq]
  unfold traceInner
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `‖S(aX + bY)‖² = a² ‖S(X)‖² + 2ab ⟨S(X), S(Y)⟩ + b² ‖S(Y)‖²`. -/
lemma measSq_lincomb {n p m : ℕ} (A : Fin m → Matrix (Fin n) (Fin p) ℝ)
    (X Y : Matrix (Fin n) (Fin p) ℝ) (a b : ℝ) :
    IRLSM.Convergence.measSq A (a • X + b • Y) =
      a ^ 2 * IRLSM.Convergence.measSq A X
        + 2 * a * b * (∑ l, observationOp A X l * observationOp A Y l)
        + b ^ 2 * IRLSM.Convergence.measSq A Y := by
  unfold IRLSM.Convergence.measSq observationOp
  simp only [traceInner_lincomb, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- A matrix of Frobenius norm zero is the zero matrix. -/
lemma eq_zero_of_frob_eq_zero {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (h : frobeniusNorm X = 0) : X = 0 := by
  have h2 : ∑ i, ∑ j, X i j ^ 2 = 0 := by
    rw [← frob_sq, h]
    norm_num
  ext i j
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (X i j))).1 h2 i (Finset.mem_univ i)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (X i j))).1 h3 j (Finset.mem_univ j)
  simpa using h4

/-- The measurement vector of the zero matrix is zero. -/
lemma obs_zero {n p m : ℕ} (A : Fin m → Matrix (Fin n) (Fin p) ℝ) (l : Fin m) :
    observationOp A 0 l = 0 := by
  simp [observationOp, traceInner]

/-- The polarisation estimate for a single `δ` satisfying the two-sided restricted isometry
bounds on matrices of rank at most `k`:
`‖X‖_F ‖Y‖_F |⟨S(X), S(Y)⟩| ≤ δ (‖X‖_F ‖Y‖_F)²`. -/
lemma cross_le_of_rip {n p m : ℕ} (A : Fin m → Matrix (Fin n) (Fin p) ℝ) (k : ℕ)
    (X Y : Matrix (Fin n) (Fin p) ℝ) (hrank : X.rank + Y.rank ≤ k)
    (horth : traceInner X Y = 0) (δ : ℝ)
    (h : ∀ Z : Matrix (Fin n) (Fin p) ℝ, Z.rank ≤ k →
      (1 - δ) * frobeniusNorm Z ^ 2 ≤ IRLSM.Convergence.measSq A Z ∧
        IRLSM.Convergence.measSq A Z ≤ (1 + δ) * frobeniusNorm Z ^ 2) :
    (frobeniusNorm X * frobeniusNorm Y) *
        |∑ l, observationOp A X l * observationOp A Y l| ≤
      δ * (frobeniusNorm X * frobeniusNorm Y) ^ 2 := by
  have hx0 : 0 ≤ frobeniusNorm X := Real.sqrt_nonneg _
  have hy0 : 0 ≤ frobeniusNorm Y := Real.sqrt_nonneg _
  -- the restricted isometry bounds for `‖Y‖ • X + ‖X‖ • Y` and `‖Y‖ • X - ‖X‖ • Y`
  have h1 := h (frobeniusNorm Y • X + frobeniusNorm X • Y)
    ((rank_lincomb_le X Y _ _).trans hrank)
  have h2 := h (frobeniusNorm Y • X + (-frobeniusNorm X) • Y)
    ((rank_lincomb_le X Y _ _).trans hrank)
  rw [frob_sq_lincomb, measSq_lincomb, horth] at h1 h2
  obtain ⟨h1l, h1u⟩ := h1
  obtain ⟨h2l, h2u⟩ := h2
  rw [← abs_of_nonneg (mul_nonneg hx0 hy0), ← abs_mul, abs_of_nonneg (mul_nonneg hx0 hy0)]
  refine abs_le.2 ⟨?_, ?_⟩
  · -- upper bound for the difference, lower bound for the sum
    linarith [h2u, h1l]
  · -- upper bound for the sum, lower bound for the difference
    linarith [h1u, h2l]

end SolIRLSMLemma69

theorem solution {n p m : ℕ} (A : Fin m → Matrix (Fin n) (Fin p) ℝ) (k : ℕ)
    (hδ : 0 < IRLSM.Convergence.ripConst A k) (X Y : Matrix (Fin n) (Fin p) ℝ)
    (hrank : X.rank + Y.rank ≤ k) (horth : traceInner X Y = 0) :
    |∑ l, observationOp A X l * observationOp A Y l| ≤
      IRLSM.Convergence.ripConst A k * frobeniusNorm X * frobeniusNorm Y := by
  have hx0 : 0 ≤ frobeniusNorm X := Real.sqrt_nonneg _
  have hy0 : 0 ≤ frobeniusNorm Y := Real.sqrt_nonneg _
  -- the defining set of `ripConst A k` is nonempty, because its infimum is positive
  have hne : {δ : ℝ | 0 ≤ δ ∧ ∀ Z : Matrix (Fin n) (Fin p) ℝ, Z.rank ≤ k →
      (1 - δ) * frobeniusNorm Z ^ 2 ≤ IRLSM.Convergence.measSq A Z ∧
        IRLSM.Convergence.measSq A Z ≤ (1 + δ) * frobeniusNorm Z ^ 2}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : IRLSM.Convergence.ripConst A k = 0 := by
      unfold IRLSM.Convergence.ripConst
      rw [hempty]
      exact Real.sInf_empty
    exact absurd hδ (by rw [h0]; exact lt_irrefl 0)
  rcases (mul_nonneg hx0 hy0).eq_or_lt with hxy | hxy
  · -- degenerate case `‖X‖_F ‖Y‖_F = 0`: one of the matrices is zero and both sides vanish
    have hzero : ∑ l, observationOp A X l * observationOp A Y l = 0 := by
      rcases mul_eq_zero.1 hxy.symm with hx | hy
      · have hX := SolIRLSMLemma69.eq_zero_of_frob_eq_zero X hx
        subst hX
        simp only [SolIRLSMLemma69.obs_zero, zero_mul, Finset.sum_const_zero]
      · have hY := SolIRLSMLemma69.eq_zero_of_frob_eq_zero Y hy
        subst hY
        simp only [SolIRLSMLemma69.obs_zero, mul_zero, Finset.sum_const_zero]
    rw [hzero, abs_zero, mul_assoc, ← hxy, mul_zero]
  · -- main case: `|⟨S(X), S(Y)⟩| / (‖X‖_F ‖Y‖_F)` is a lower bound of the defining set
    have hle : |∑ l, observationOp A X l * observationOp A Y l| /
        (frobeniusNorm X * frobeniusNorm Y) ≤ IRLSM.Convergence.ripConst A k := by
      refine le_csInf hne ?_
      rintro δ ⟨-, hδS⟩
      have hk := SolIRLSMLemma69.cross_le_of_rip A k X Y hrank horth δ hδS
      rw [div_le_iff₀ hxy]
      refine le_of_mul_le_mul_left ?_ hxy
      calc (frobeniusNorm X * frobeniusNorm Y) *
            |∑ l, observationOp A X l * observationOp A Y l|
          ≤ δ * (frobeniusNorm X * frobeniusNorm Y) ^ 2 := hk
        _ = (frobeniusNorm X * frobeniusNorm Y) * (δ * (frobeniusNorm X * frobeniusNorm Y)) := by
            ring
    rw [mul_assoc]
    exact (div_le_iff₀ hxy).1 hle
