-- Prove2me | solution 1 for star_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:44.999281+00:00
-- url     : https://prove2.me/submissions/b35f2a16-c061-4a3d-a78d-aaf866fb764e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_f8.hex_be.Thm_sub_mul_inverse
public import Theorems.hex_8e.hex_36.Thm_inverse_mul_sub
public import Theorems.hex_ca.hex_60.Thm_star_of_inv

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}
theorem _root_.solution (hWu : W ∈ unitary (E →L[ℂ] E)) (hW : IsUnit (1 - W)) :
    star (Ring.inverse (1 - W)) = -(Ring.inverse (1 - W) * W) :=
  star_of_inv (Unitary.star_mul_self_of_mem hWu) (sub_mul_inverse hW) (inverse_mul_sub hW)
