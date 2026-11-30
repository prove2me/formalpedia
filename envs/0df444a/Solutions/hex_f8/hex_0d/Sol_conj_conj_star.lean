-- Prove2me | solution 1 for conj_conj_star
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:12:11.312789+00:00
-- url     : https://prove2.me/submissions/c7524509-19c9-442b-836f-403a7a11ad8c

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {M : E →L[ℂ] E} (hM : M ∈ unitary (E →L[ℂ] E)) (A : E →L[ℂ] E) :
    star M * (M * A * star M) * star (star M) = A := by
  rw [star_star]
  have h1 : star M * M = 1 := Unitary.star_mul_self_of_mem hM
  have h2 : M * star M = 1 := Unitary.mul_star_self_of_mem hM
  calc star M * (M * A * star M) * M = (star M * M) * A * (star M * M) := by
        simp only [mul_assoc]
    _ = A := by rw [h1, one_mul, mul_one]
