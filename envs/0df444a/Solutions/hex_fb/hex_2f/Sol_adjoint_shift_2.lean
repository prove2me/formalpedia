-- Prove2me | solution 2 for adjoint_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:24.537887+00:00
-- url     : https://prove2.me/submissions/5b26fc85-15ea-44a7-8be2-e8977b2823ee

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal
theorem _root_.solution : ContinuousLinearMap.adjoint shift = shiftAdj := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable (fun n : ℕ => ⟪x n, (shift y) n⟫_ℂ) :=
    lp.summable_inner x (shift y)
  rw [hsum.tsum_eq_zero_add]
  simp [show ∀ y : L2N, shift y 0 = 0 from fun _ => rfl,
    show ∀ (y : L2N) (n : ℕ), shift y (n + 1) = y n from fun _ _ => rfl]
