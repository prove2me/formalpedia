-- Prove2me | solution 1 for QPurityAmp.Choi.lemma_S2_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:17:02.098486+00:00
-- url     : https://prove2.me/submissions/4faaa586-4b61-41d4-8656-f725892f7bca

import Mathlib
import Definitions.hex_2a.hex_9f.Def_QPurityAmp_Choi_OptimalChoi

set_option autoImplicit false

namespace QPAS23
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

theorem main {d : ℕ} [NeZero d] {ι : Type} [Fintype ι] [DecidableEq ι] :
    (∀ X : Matrix (Fin d × ι) (Fin d × ι) ℂ, projP (projP X) = projP X) ∧
      (∀ X Y : Matrix (Fin d × ι) (Fin d × ι) ℂ,
        (Xᴴ * projP Y).trace = ((projP X)ᴴ * Y).trace) := by
  refine ⟨projP_idem, fun X Y => ?_⟩
  unfold projP
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.conjTranspose_sub, Matrix.sub_mul,
    Matrix.trace_sub, tr_left, tr_right]
  congr 2
  simp

end QPAS23

open QPurityAmp.Choi in
open scoped Matrix in
theorem solution {d : ℕ} [NeZero d] {ι : Type} [Fintype ι] [DecidableEq ι] :
    (∀ X : Matrix (Fin d × ι) (Fin d × ι) ℂ, projP (projP X) = projP X) ∧
      (∀ X Y : Matrix (Fin d × ι) (Fin d × ι) ℂ,
        (Xᴴ * projP Y).trace = ((projP X)ᴴ * Y).trace) :=
  QPAS23.main

#print axioms solution
