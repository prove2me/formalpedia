-- Prove2me | solution 1 for norm_add_sq_of_mem_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:00:54.18839+00:00
-- url     : https://prove2.me/submissions/833f30ed-b604-40c1-a410-341ef8dbcf19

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
omit [CompleteSpace E]
theorem _root_.solution {K : Submodule ℂ E} {a b : E} (ha : a ∈ K)
    (hb : b ∈ Kᗮ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h : ⟪a, b⟫_ℂ = 0 := (Submodule.mem_orthogonal' K b).1 hb a ha |> fun h => by
    rw [← inner_conj_symm, h, map_zero]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a b h
  nlinarith [this]
