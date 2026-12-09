-- Prove2me | solution 1 for HKOT23.FiniteSampler.haar_chain_gap_energy_comparison
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:32:42.626635+00:00
-- url     : https://prove2.me/submissions/787a7160-5390-4970-8ce1-94776c5b8454

import Mathlib

set_option autoImplicit false
set_option linter.all false

open ContinuousLinearMap InnerProductSpace

private theorem projector_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q : E →L[ℂ] E) (hQ : Q.IsSymmetric) (hQQ : Q*Q=Q) (x : E) :
    ‖x-Q x‖^2 = ‖x‖^2 - (inner ℂ (Q x) x).re := by
  let y := x-Q x
  have E : Q (Q x) = Q x := DFunLike.congr_fun hQQ x
  have hz : Q y = 0 := by simp [y,map_sub,E]
  have horth : inner ℂ y (Q x) = 0 := by
    have H : inner ℂ (Q y) x = inner ℂ y (Q x) := hQ y x
    rw [← H,hz,inner_zero_left]
  calc
    ‖x-Q x‖^2 = (inner ℂ y y).re := (norm_sq_eq_re_inner (𝕜 := ℂ) y)
    _ = (inner ℂ y x).re := by
      change (inner ℂ y (x-Q x)).re = _
      rw [inner_sub_right,horth,sub_zero]
    _ = _ := by
      change (inner ℂ (x-Q x) x).re = _
      rw [inner_sub_left,Complex.sub_re,norm_sq_eq_re_inner (𝕜:=ℂ)]
      rfl

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (n : ℕ) (hn : 0 < n) (Q : Fin n → E →L[ℂ] E) (P : E →L[ℂ] E)
    (hQ : ∀ i, (Q i).IsSymmetric) (hQQ : ∀ i, Q i*Q i=Q i)
    (gamma : ℝ)
    (hgap : ‖((n:ℂ)⁻¹ • (∑ i, Q i))-P‖ ≤ 1-gamma)
    (x : E) (hx : P x = 0) :
    (n:ℝ)*gamma*‖x‖^2 ≤ ∑ i, ‖x-Q i x‖^2 := by
  let A : E →L[ℂ] E := ∑ i, Q i
  let T : E →L[ℂ] E := ((n:ℂ)⁻¹ • A)-P
  have hT : ‖T‖ ≤ 1-gamma := hgap
  have E (i : Fin n) : ‖x-Q i x‖^2 = ‖x‖^2-(inner ℂ (Q i x) x).re :=
    projector_energy (Q i) (hQ i) (hQQ i) x
  simp_rw [E]
  rw [Finset.sum_sub_distrib]
  have hSum : (∑ i : Fin n, (inner ℂ (Q i x) x).re) = (inner ℂ (A x) x).re := by
    simp [A,ContinuousLinearMap.sum_apply, sum_inner,map_sum]
  have hOp : (inner ℂ (A x) x).re = (n:ℝ)*(inner ℂ (T x) x).re := by
    have H : A x = (n:ℂ) • T x := by
      change A x = (n:ℂ) • ((((n:ℂ)⁻¹ • A)-P) x)
      rw [sub_apply,smul_apply,hx,sub_zero,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hn.ne'),one_smul]
    rw [H,inner_smul_left]
    simp
  have hAbs : (inner ℂ (T x) x).re ≤ (1-gamma)*‖x‖^2 := by
    calc
      _ ≤ ‖inner ℂ (T x) x‖ := Complex.re_le_norm _
      _ ≤ ‖T x‖*‖x‖ := norm_inner_le_norm _ _
      _ ≤ ((1-gamma)*‖x‖)*‖x‖ := mul_le_mul_of_nonneg_right
        ((T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  rw [hSum,hOp]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have J := mul_le_mul_of_nonneg_left hAbs (Nat.cast_nonneg (α:=ℝ) n)
  linarith
