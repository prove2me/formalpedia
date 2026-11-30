-- Prove2me | solution 1 for diagSum_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:54:49.645626+00:00
-- url     : https://prove2.me/submissions/5122b226-29f2-456f-9126-70af1880663c

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution (M A : E →L[ℂ] E) {n : ℕ} (v : Fin n → E) :
    diagSum (M * A * star M) v = diagSum A (fun i => star M (v i)) := by
  unfold diagSum
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.adjoint_inner_left]
