-- Prove2me | solution 1 for mem_orthogonal_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:38.081766+00:00
-- url     : https://prove2.me/submissions/91e2ea62-bc0f-4f47-8a1f-9118172389fd

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_90.hex_35.Thm_star_apply_of_eigen

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) {e : ℂ}
    (he : ‖e‖ = 1) {K : Submodule ℂ E} (heig : ∀ k ∈ K, U k = e • k) {x : E} (hx : x ∈ Kᗮ) :
    U x ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal]
  intro k hk
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    star_apply_of_eigen hU he (heig k hk), inner_smul_left,
    (Submodule.mem_orthogonal K x).1 hx k hk, mul_zero]
