-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P57.positive_trace_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T05:18:27.733099+00:00
-- url     : https://prove2.me/submissions/70d6b000-8576-4bbe-9003-978a30cf7764

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

noncomputable section

namespace PTI

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Trace of a functional calculus, in terms of the eigenvalues. -/
theorem trace_cfc (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.trace_diagonal]

theorem trace_cfc_re (A : Matrix n n ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i, f (hA.eigenvalues i) := by
  rw [trace_cfc A hA f, Complex.re_sum]
  simp

/-- The trace is the sum of the eigenvalues. -/
theorem trace_re_eq (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    A.trace.re = ∑ i, hA.eigenvalues i := by
  conv_lhs => rw [← cfc_id ℝ A]
  rw [trace_cfc_re A hA id]
  rfl

/-- The trace of a power is the sum of the powered eigenvalues. -/
theorem trace_pow_re_eq (A : Matrix n n ℂ) (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace.re = ∑ i, hA.eigenvalues i ^ k := by
  conv_lhs => rw [← cfc_pow_id (R := ℝ) A k]
  exact trace_cfc_re A hA (· ^ k)

/-- Square of the sum of eigenvalues is bounded by rank times the sum of their squares. -/
theorem sq_sum_le_rank_mul_sum_sq (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (∑ i, hA.eigenvalues i) ^ 2 ≤ (A.rank : ℝ) * ∑ i, hA.eigenvalues i ^ 2 := by
  classical
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0), hA.eigenvalues i
      = ∑ i, hA.eigenvalues i := Finset.sum_filter_ne_zero _
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0), hA.eigenvalues i ^ 2
      = ∑ i, hA.eigenvalues i ^ 2 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i _ hni
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
    rw [hni]; ring
  have hcard : (A.rank : ℝ)
      = ((Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0)).card : ℝ) := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [← h1, ← h2, hcard]
  exact sq_sum_le_card_mul_sum_sq

/-- Two applications of Cauchy-Schwarz give `(∑ t²)³ ≤ (∑ t)² (∑ t⁴)`. -/
theorem cube_ineq (t : n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∑ i, t i ^ 2) ^ 3 ≤ (∑ i, t i) ^ 2 * (∑ i, t i ^ 4) := by
  set S := ∑ i, t i ^ 2 with hSd
  set R := ∑ i, t i with hRd
  set T := ∑ i, t i ^ 3 with hTd
  set Q := ∑ i, t i ^ 4 with hQd
  have hSn : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hRn : 0 ≤ R := Finset.sum_nonneg (fun i _ => ht i)
  have hQn : 0 ≤ Q := Finset.sum_nonneg (fun i _ => pow_nonneg (ht i) 4)
  have cs1 : S ^ 2 ≤ R * T := by
    rw [hSd, hRd, hTd]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ => ht i) (fun i _ => pow_nonneg (ht i) 3) (fun i _ => le_of_eq (by ring))
  have cs2 : T ^ 2 ≤ S * Q := by
    rw [hSd, hTd, hQd]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ => sq_nonneg _) (fun i _ => pow_nonneg (ht i) 4) (fun i _ => le_of_eq (by ring))
  rcases eq_or_lt_of_le hSn with hS0 | hS0
  · rw [← hS0]
    have : (0:ℝ) ^ 3 = 0 := by ring
    rw [this]
    positivity
  · have h4 : S ^ 4 ≤ R ^ 2 * T ^ 2 := by
      have hsq : (S ^ 2) ^ 2 ≤ (R * T) ^ 2 := pow_le_pow_left₀ (by positivity) cs1 2
      nlinarith [hsq]
    have h5 : R ^ 2 * T ^ 2 ≤ R ^ 2 * (S * Q) := mul_le_mul_of_nonneg_left cs2 (by positivity)
    refine le_of_mul_le_mul_right ?_ hS0
    calc S ^ 3 * S = S ^ 4 := by ring
      _ ≤ R ^ 2 * (S * Q) := le_trans h4 h5
      _ = R ^ 2 * Q * S := by ring

/-- `√μ` squares back to `μ` for nonnegative `μ`, pointwise. -/
theorem sqrt_sq_eq {A : Matrix n n ℂ} (hA : A.PosSemidef) (i : n) :
    Real.sqrt (hA.1.eigenvalues i) ^ 2 = hA.1.eigenvalues i :=
  Real.sq_sqrt (hA.eigenvalues_nonneg i)

/-- **Lemma: the positive trace inequality.** -/
theorem positive_trace_inequality {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (X : Matrix I I ℂ) (Y : Matrix J J ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrace : X.trace.re = (cfc Real.sqrt Y).trace.re) :
    Y.trace.re ^ 3 / ((Matrix.rank X : ℝ) * (Y ^ 2).trace.re) ≤ (X ^ 2).trace.re := by
  classical
  set lam := hX.1.eigenvalues with hlam
  set t : J → ℝ := fun j => Real.sqrt (hY.1.eigenvalues j) with htdef
  have htn : ∀ j, 0 ≤ t j := fun j => Real.sqrt_nonneg _
  have hts : ∀ j, t j ^ 2 = hY.1.eigenvalues j := fun j => sqrt_sq_eq hY j
  -- the five trace identities
  have hTrY : Y.trace.re = ∑ j, t j ^ 2 := by
    rw [trace_re_eq Y hY.1]; exact Finset.sum_congr rfl (fun j _ => (hts j).symm)
  have hTrsqY : (cfc Real.sqrt Y).trace.re = ∑ j, t j := trace_cfc_re Y hY.1 Real.sqrt
  have hTrY2 : (Y ^ 2).trace.re = ∑ j, t j ^ 4 := by
    rw [trace_pow_re_eq Y hY.1 2]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hts j]; ring
  have hTrX : X.trace.re = ∑ i, lam i := trace_re_eq X hX.1
  have hTrX2 : (X ^ 2).trace.re = ∑ i, lam i ^ 2 := trace_pow_re_eq X hX.1 2
  -- nonnegativity
  have hX2n : 0 ≤ (X ^ 2).trace.re := by
    rw [hTrX2]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hY2n : 0 ≤ (Y ^ 2).trace.re := by
    rw [hTrY2]; exact Finset.sum_nonneg (fun j _ => pow_nonneg (htn j) 4)
  have hrkn : (0:ℝ) ≤ (Matrix.rank X : ℝ) := Nat.cast_nonneg _
  rcases eq_or_lt_of_le (mul_nonneg hrkn hY2n) with hden | hden
  · rw [← hden, div_zero]; exact hX2n
  · rw [div_le_iff₀ hden]
    -- (Tr Y)^3 ≤ (∑ t)^2 * Tr Y^2 ≤ (rank X * Tr X^2) * Tr Y^2
    have hcube : Y.trace.re ^ 3 ≤ (∑ j, t j) ^ 2 * (Y ^ 2).trace.re := by
      rw [hTrY, hTrY2]; exact cube_ineq t htn
    have hrank : (∑ j, t j) ^ 2 ≤ (Matrix.rank X : ℝ) * (X ^ 2).trace.re := by
      rw [hTrX2, ← hTrsqY, ← htrace, hTrX]
      exact sq_sum_le_rank_mul_sum_sq X hX.1
    calc Y.trace.re ^ 3 ≤ (∑ j, t j) ^ 2 * (Y ^ 2).trace.re := hcube
      _ ≤ ((Matrix.rank X : ℝ) * (X ^ 2).trace.re) * (Y ^ 2).trace.re :=
          mul_le_mul_of_nonneg_right hrank hY2n
      _ = (X ^ 2).trace.re * ((Matrix.rank X : ℝ) * (Y ^ 2).trace.re) := by ring

end PTI

-- ===== the target theorem, at top level =====

open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

theorem solution {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (X : Matrix I I ℂ) (Y : Matrix J J ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htrace : X.trace.re = (cfc Real.sqrt Y).trace.re) :
    Y.trace.re ^ 3 / ((Matrix.rank X : ℝ) * (Y^2).trace.re) ≤
      (X^2).trace.re :=
  PTI.positive_trace_inequality X Y hX hY htrace

end
