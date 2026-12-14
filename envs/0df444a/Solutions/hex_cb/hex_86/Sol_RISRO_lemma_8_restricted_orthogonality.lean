-- Prove2me | solution 1 for RISRO.lemma_8_restricted_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:37.877237+00:00
-- url     : https://prove2.me/submissions/f817dd12-10e8-45d5-950f-c0dca8d34212

import Mathlib
import Definitions.hex_74.hex_04.Def_IRLSM_Convergence_Basic

open HighDimStat.MatrixRank Matrix IRLSM.Convergence

namespace RISROLemma8Aux

variable {p₁ p₂ n : ℕ}

/-- `traceInner` is linear in its second argument. -/
theorem traceInner_comb (B Z₁ Z₂ : Matrix (Fin p₁) (Fin p₂) ℝ) (s t : ℝ) :
    traceInner B (s • Z₁ + t • Z₂) = s * traceInner B Z₁ + t * traceInner B Z₂ := by
  simp only [traceInner, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The squared Frobenius norm is the sum of the squared entries. -/
theorem frobeniusNorm_sq (X : Matrix (Fin p₁) (Fin p₂) ℝ) :
    frobeniusNorm X ^ 2 = ∑ i, ∑ j, (X i j) ^ 2 := by
  unfold frobeniusNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

/-- Expansion of the squared Frobenius norm of a linear combination. -/
theorem frobeniusNorm_sq_comb (Z₁ Z₂ : Matrix (Fin p₁) (Fin p₂) ℝ) (s t : ℝ) :
    frobeniusNorm (s • Z₁ + t • Z₂) ^ 2 =
      s ^ 2 * frobeniusNorm Z₁ ^ 2 + 2 * s * t * traceInner Z₁ Z₂ +
        t ^ 2 * frobeniusNorm Z₂ ^ 2 := by
  simp only [frobeniusNorm_sq, traceInner, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Expansion of the squared measurement norm of a linear combination. -/
theorem measSq_comb (A : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ)
    (Z₁ Z₂ : Matrix (Fin p₁) (Fin p₂) ℝ) (s t : ℝ) :
    measSq A (s • Z₁ + t • Z₂) =
      s ^ 2 * measSq A Z₁ + 2 * s * t * (∑ i, observationOp A Z₁ i * observationOp A Z₂ i) +
        t ^ 2 * measSq A Z₂ := by
  simp only [measSq, observationOp, traceInner_comb, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The rank of a linear combination is at most the sum of the ranks. -/
theorem rank_comb_le (Z₁ Z₂ : Matrix (Fin p₁) (Fin p₂) ℝ) (s t : ℝ) :
    (s • Z₁ + t • Z₂).rank ≤ Z₁.rank + Z₂.rank := by
  have h1 : (s • Z₁ + t • Z₂).rank ≤ (s • Z₁).rank + (t • Z₂).rank := by
    unfold Matrix.rank
    rw [Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have h2 : ∀ (c : ℝ) (Z : Matrix (Fin p₁) (Fin p₂) ℝ), (c • Z).rank ≤ Z.rank := by
    intro c Z
    have hZ : c • Z = Z * (c • (1 : Matrix (Fin p₂) (Fin p₂) ℝ)) := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    rw [hZ]
    exact Matrix.rank_mul_le_left _ _
  exact h1.trans (Nat.add_le_add (h2 s Z₁) (h2 t Z₂))

/-- Cauchy–Schwarz for the trace inner product. -/
theorem traceInner_sq_le (B X : Matrix (Fin p₁) (Fin p₂) ℝ) :
    traceInner B X ^ 2 ≤ frobeniusNorm B ^ 2 * frobeniusNorm X ^ 2 := by
  rw [frobeniusNorm_sq, frobeniusNorm_sq]
  unfold traceInner
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The set whose infimum defines `ripConst` is nonempty. -/
theorem ripSet_nonempty (A : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ) (k : ℕ) :
    {δ : ℝ | 0 ≤ δ ∧ ∀ X : Matrix (Fin p₁) (Fin p₂) ℝ, X.rank ≤ k →
      (1 - δ) * frobeniusNorm X ^ 2 ≤ measSq A X ∧
        measSq A X ≤ (1 + δ) * frobeniusNorm X ^ 2}.Nonempty := by
  have hC0 : 0 ≤ ∑ l, frobeniusNorm (A l) ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  refine ⟨1 + ∑ l, frobeniusNorm (A l) ^ 2, by linarith, fun X _ => ?_⟩
  have hX : 0 ≤ frobeniusNorm X ^ 2 := sq_nonneg _
  have hm0 : 0 ≤ measSq A X := Finset.sum_nonneg fun l _ => sq_nonneg _
  have hm : measSq A X ≤ (∑ l, frobeniusNorm (A l) ^ 2) * frobeniusNorm X ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => traceInner_sq_le (A l) X
  have hCF : 0 ≤ (∑ l, frobeniusNorm (A l) ^ 2) * frobeniusNorm X ^ 2 := mul_nonneg hC0 hX
  constructor
  · have h : (1 - (1 + ∑ l, frobeniusNorm (A l) ^ 2)) * frobeniusNorm X ^ 2 =
        -((∑ l, frobeniusNorm (A l) ^ 2) * frobeniusNorm X ^ 2) := by ring
    rw [h]
    linarith
  · have h : (1 + (1 + ∑ l, frobeniusNorm (A l) ^ 2)) * frobeniusNorm X ^ 2 =
        2 * frobeniusNorm X ^ 2 + (∑ l, frobeniusNorm (A l) ^ 2) * frobeniusNorm X ^ 2 := by ring
    rw [h]
    linarith

/-- A matrix of Frobenius norm zero has zero measurements. -/
theorem observationOp_eq_zero (A : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ)
    (Z : Matrix (Fin p₁) (Fin p₂) ℝ) (h : frobeniusNorm Z = 0) (i : Fin n) :
    observationOp A Z i = 0 := by
  have h1 : observationOp A Z i ^ 2 ≤ frobeniusNorm (A i) ^ 2 * frobeniusNorm Z ^ 2 :=
    traceInner_sq_le (A i) Z
  have h2 : frobeniusNorm (A i) ^ 2 * frobeniusNorm Z ^ 2 = 0 := by
    rw [h]
    ring
  rw [h2] at h1
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h1 (sq_nonneg _))

/-- Polarization: if `δ` satisfies the two-sided restricted isometry bounds at rank `k`, and
`Z₁`, `Z₂` are orthogonal with total rank at most `k`, then the cross term of the measurements
is controlled for every pair of real weights. -/
theorem polar (A : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ) (k : ℕ)
    (Z₁ Z₂ : Matrix (Fin p₁) (Fin p₂) ℝ)
    (hrank : Z₁.rank + Z₂.rank ≤ k) (horth : traceInner Z₁ Z₂ = 0) (δ : ℝ)
    (hδ : ∀ X : Matrix (Fin p₁) (Fin p₂) ℝ, X.rank ≤ k →
      (1 - δ) * frobeniusNorm X ^ 2 ≤ measSq A X ∧
        measSq A X ≤ (1 + δ) * frobeniusNorm X ^ 2) (s t : ℝ) :
    2 * s * t * (∑ i, observationOp A Z₁ i * observationOp A Z₂ i) ≤
      δ * (s ^ 2 * frobeniusNorm Z₁ ^ 2 + t ^ 2 * frobeniusNorm Z₂ ^ 2) := by
  have hp := (hδ (s • Z₁ + t • Z₂) ((rank_comb_le Z₁ Z₂ s t).trans hrank)).2
  have hm := (hδ (s • Z₁ + (-t) • Z₂) ((rank_comb_le Z₁ Z₂ s (-t)).trans hrank)).1
  rw [measSq_comb, frobeniusNorm_sq_comb, horth] at hp hm
  linarith

end RISROLemma8Aux

theorem solution {p₁ p₂ n : ℕ} (A : Fin n → Matrix (Fin p₁) (Fin p₂) ℝ)
    (k : ℕ) (Z₁ Z₂ : Matrix (Fin p₁) (Fin p₂) ℝ)
    (hrank : Z₁.rank + Z₂.rank ≤ k) (horth : traceInner Z₁ Z₂ = 0) :
    |∑ i, observationOp A Z₁ i * observationOp A Z₂ i| ≤
      ripConst A k * frobeniusNorm Z₁ * frobeniusNorm Z₂ := by
  have ha0 : 0 ≤ frobeniusNorm Z₁ := Real.sqrt_nonneg _
  have hb0 : 0 ≤ frobeniusNorm Z₂ := Real.sqrt_nonneg _
  rcases ha0.eq_or_lt with ha | ha
  · -- `Z₁` has Frobenius norm zero: both sides vanish
    have hc : ∑ i, observationOp A Z₁ i * observationOp A Z₂ i = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [RISROLemma8Aux.observationOp_eq_zero A Z₁ ha.symm i, zero_mul]
    rw [hc, ← ha, abs_zero, mul_zero, zero_mul]
  rcases hb0.eq_or_lt with hb | hb
  · -- `Z₂` has Frobenius norm zero: both sides vanish
    have hc : ∑ i, observationOp A Z₁ i * observationOp A Z₂ i = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [RISROLemma8Aux.observationOp_eq_zero A Z₂ hb.symm i, mul_zero]
    rw [hc, ← hb, abs_zero, mul_zero]
  -- main case: both Frobenius norms are positive
  have hab : 0 < frobeniusNorm Z₁ * frobeniusNorm Z₂ := mul_pos ha hb
  have key : |∑ i, observationOp A Z₁ i * observationOp A Z₂ i| /
      (frobeniusNorm Z₁ * frobeniusNorm Z₂) ≤ ripConst A k := by
    refine le_csInf (RISROLemma8Aux.ripSet_nonempty A k) ?_
    rintro δ ⟨-, hδ⟩
    have h1 := RISROLemma8Aux.polar A k Z₁ Z₂ hrank horth δ hδ
      (frobeniusNorm Z₂) (frobeniusNorm Z₁)
    have h2 := RISROLemma8Aux.polar A k Z₁ Z₂ hrank horth δ hδ
      (frobeniusNorm Z₂) (-frobeniusNorm Z₁)
    have h3 : 2 * (frobeniusNorm Z₁ * frobeniusNorm Z₂) *
        (∑ i, observationOp A Z₁ i * observationOp A Z₂ i) ≤
        2 * (frobeniusNorm Z₁ * frobeniusNorm Z₂) *
          (δ * (frobeniusNorm Z₁ * frobeniusNorm Z₂)) := by
      linarith
    have h4 : 2 * (frobeniusNorm Z₁ * frobeniusNorm Z₂) *
        (-∑ i, observationOp A Z₁ i * observationOp A Z₂ i) ≤
        2 * (frobeniusNorm Z₁ * frobeniusNorm Z₂) *
          (δ * (frobeniusNorm Z₁ * frobeniusNorm Z₂)) := by
      linarith
    have h2ab : 0 < 2 * (frobeniusNorm Z₁ * frobeniusNorm Z₂) := by linarith
    have h5 := le_of_mul_le_mul_left h3 h2ab
    have h6 := le_of_mul_le_mul_left h4 h2ab
    rw [div_le_iff₀ hab]
    exact abs_le.mpr ⟨by linarith, h5⟩
  rw [mul_assoc]
  exact (div_le_iff₀ hab).mp key
