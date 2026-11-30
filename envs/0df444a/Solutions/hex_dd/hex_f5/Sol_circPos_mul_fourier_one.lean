-- Prove2me | solution 1 for circPos_mul_fourier_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:35.726945+00:00
-- url     : https://prove2.me/submissions/43a7ae26-4cea-430b-83ec-5dfbdd7a9214

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_5b.hex_bb.Thm_circPos_apply
public import Theorems.hex_cb.hex_0c.Thm_circCoeff_mul_fourier
public import Theorems.hex_6a.hex_3a.Thm_e0_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution (g : CircFun) :
    circPos (g * fourier 1) = shift (circPos g) + circCoeff 0 g • e0 := by
  ext n
  rw [circPos_apply, circCoeff_mul_fourier]
  cases n with
  | zero =>
      change circCoeff 0 g = 0 + circCoeff 0 g * 1
      simp
  | succ n =>
    simp only [lp.coeFn_add, Pi.add_apply, 
      show ∀ (y : L2N) (n : ℕ), shift y (n + 1) = y n from fun _ _ => rfl, lp.coeFn_smul, Pi.smul_apply,
      e0_apply, circPos_apply]
    simp
