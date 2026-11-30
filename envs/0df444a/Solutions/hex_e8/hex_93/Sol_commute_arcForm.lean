-- Prove2me | solution 1 for commute_arcForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:59.715792+00:00
-- url     : https://prove2.me/submissions/614f3d0d-6cfb-46e6-b65e-777d4c5eb3b8

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) (c : ℝ) :
    U * arcForm U c = arcForm U c * U := by
  have h1 : U * star U = star U * U := by
    rw [Unitary.mul_star_self_of_mem hU, Unitary.star_mul_self_of_mem hU]
  unfold arcForm
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul,
    h1]
