-- Prove2me | solution 1 for sub_mul_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:20:16.414134+00:00
-- url     : https://prove2.me/submissions/567cff0b-20c4-48f2-9e81-279fc362e062

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}
omit [CompleteSpace E]
theorem _root_.solution (hW : IsUnit (1 - W)) : (1 - W) * Ring.inverse (1 - W) = 1 :=
  Ring.mul_inverse_cancel _ hW
