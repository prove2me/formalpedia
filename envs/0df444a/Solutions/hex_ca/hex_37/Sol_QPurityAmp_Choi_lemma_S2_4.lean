-- Prove2me | solution 1 for QPurityAmp.Choi.lemma_S2_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:17:35.687408+00:00
-- url     : https://prove2.me/submissions/2343cca9-5368-4420-93af-aad61d6ba0ee

import Mathlib
import Definitions.hex_2a.hex_9f.Def_QPurityAmp_Choi_OptimalChoi

set_option autoImplicit false

namespace QPAS24
open QPurityAmp.Choi
open scoped Matrix Kronecker

lemma ptl_kron {d : ℕ} {ι : Type} [Fintype ι] (c : ℂ) (M : Matrix ι ι ℂ) :
    WildeQIT.partialTraceLeft ((c • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ M) = (c * d) • M := by
  ext k l
  simp [WildeQIT.partialTraceLeft, Matrix.kroneckerMap_apply]
  ring

lemma ptl_sub {d : ℕ} {ι : Type} [Fintype ι] (X Y : Matrix (Fin d × ι) (Fin d × ι) ℂ) :
    WildeQIT.partialTraceLeft (X - Y) =
      WildeQIT.partialTraceLeft X - WildeQIT.partialTraceLeft Y := by
  ext k l; simp [WildeQIT.partialTraceLeft, Finset.sum_sub_distrib]

lemma projP_idem {d : ℕ} [NeZero d] {ι : Type} [Fintype ι]
    (X : Matrix (Fin d × ι) (Fin d × ι) ℂ) : projP (projP X) = projP X := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h0 : WildeQIT.partialTraceLeft (projP X) = 0 := by
    unfold projP
    rw [ptl_sub, ptl_kron, one_div, inv_mul_cancel₀ hd, one_smul, sub_self]
  conv_lhs => rw [projP, h0]
  simp

/-- `tr(Xᴴ (c I ⊗ M)) = c Σ_{k,l} conj((tr_out X)_{lk}) M_{lk}`. -/
lemma tr_left {d : ℕ} {ι : Type} [Fintype ι] (c : ℂ) (X : Matrix (Fin d × ι) (Fin d × ι) ℂ)
    (M : Matrix ι ι ℂ) :
    (Xᴴ * ((c • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ M)).trace =
      c * ∑ k, ∑ l, star (WildeQIT.partialTraceLeft X l k) * M l k := by
  simp [Matrix.trace, Matrix.mul_apply, WildeQIT.partialTraceLeft, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum, Matrix.conjTranspose_apply,
    star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma tr_right {d : ℕ} {ι : Type} [Fintype ι] (c : ℂ) (N : Matrix ι ι ℂ)
    (Y : Matrix (Fin d × ι) (Fin d × ι) ℂ) :
    (((c • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ N)ᴴ * Y).trace =
      star c * ∑ k, ∑ l, star (N l k) * WildeQIT.partialTraceLeft Y l k := by
  simp [Matrix.trace, Matrix.mul_apply, WildeQIT.partialTraceLeft, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum, Matrix.conjTranspose_apply, apply_ite (starRingEnd ℂ), ite_mul, Finset.sum_ite_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma tr_kron_mul {d : ℕ} {ι : Type} [Fintype ι] (c : ℂ) (M : Matrix ι ι ℂ)
    (T : Matrix (Fin d × ι) (Fin d × ι) ℂ) :
    (((c • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ M) * T).trace =
      c * (M * WildeQIT.partialTraceLeft T).trace := by
  simp [Matrix.trace, Matrix.mul_apply, WildeQIT.partialTraceLeft, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.mul_sum, ite_mul, Finset.sum_ite_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

variable {d : ℕ} [NeZero d] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- On feasible `T`, `tr(C T) = tr(P(C) T) + tr(tr_out C)/d`. -/
lemma obj_split (C T : Matrix (Fin d × ι) (Fin d × ι) ℂ)
    (hT : WildeQIT.partialTraceLeft T = 1) :
    (C * T).trace = (projP C * T).trace + (1 / (d : ℂ)) * (WildeQIT.partialTraceLeft C).trace := by
  unfold projP
  rw [Matrix.sub_mul, Matrix.trace_sub, tr_kron_mul, hT, Matrix.mul_one]
  ring

theorem main (C₁ C₂ : Matrix (Fin d × ι) (Fin d × ι) ℂ) (A : ℝ) (hA : 0 < A)
    (hP : projP C₁ = (A : ℂ) • projP C₂) (T₀ : Matrix (Fin d × ι) (Fin d × ι) ℂ) :
    IsOptimal C₁ T₀ ↔ IsOptimal C₂ T₀ := by
  set K₁ := (1 / (d : ℂ)) * (WildeQIT.partialTraceLeft C₁).trace
  set K₂ := (1 / (d : ℂ)) * (WildeQIT.partialTraceLeft C₂).trace
  have key : ∀ T, IsChoiFeasible T →
      (C₁ * T).trace.re = A * (C₂ * T).trace.re + (K₁.re - A * K₂.re) := by
    intro T hT
    rw [obj_split C₁ T hT.2, obj_split C₂ T hT.2, hP, Matrix.smul_mul, Matrix.trace_smul]
    simp only [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    ring
  constructor
  · rintro ⟨hT₀, hopt⟩
    refine ⟨hT₀, fun T hT => ?_⟩
    have := hopt T hT
    rw [key T hT, key T₀ hT₀] at this
    have : A * (C₂ * T).trace.re ≤ A * (C₂ * T₀).trace.re := by linarith
    exact le_of_mul_le_mul_left this hA
  · rintro ⟨hT₀, hopt⟩
    refine ⟨hT₀, fun T hT => ?_⟩
    have := hopt T hT
    rw [key T hT, key T₀ hT₀]
    nlinarith

end QPAS24

open QPurityAmp.Choi in
open scoped Matrix in
theorem solution {d : ℕ} [NeZero d] {ι : Type} [Fintype ι] [DecidableEq ι]
    (C₁ C₂ : Matrix (Fin d × ι) (Fin d × ι) ℂ) (A : ℝ) (hA : 0 < A)
    (hP : projP C₁ = (A : ℂ) • projP C₂) (T₀ : Matrix (Fin d × ι) (Fin d × ι) ℂ) :
    IsOptimal C₁ T₀ ↔ IsOptimal C₂ T₀ :=
  QPAS24.main C₁ C₂ A hA hP T₀

#print axioms solution
