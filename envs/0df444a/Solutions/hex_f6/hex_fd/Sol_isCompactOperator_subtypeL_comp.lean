-- Prove2me | solution 1 for isCompactOperator_subtypeL_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:08.756901+00:00
-- url     : https://prove2.me/submissions/70ca937d-826e-469b-a06c-beed44556991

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
theorem _root_.solution (K : Submodule ℂ E) [FiniteDimensional ℂ K]
    [K.HasOrthogonalProjection] (X : K →L[ℂ] K) :
    IsCompactOperator (K.subtypeL ∘L X ∘L K.orthogonalProjection) := by
  have hX : IsCompactOperator (K.subtypeL ∘L X) := by
    refine ⟨(K.subtypeL ∘L X) '' closedBall 0 1, (isCompact_closedBall 0 1).image
      (K.subtypeL ∘L X).continuous, ?_⟩
    refine Filter.mem_of_superset (closedBall_mem_nhds 0 one_pos) fun x hx => ?_
    exact ⟨x, hx, rfl⟩
  exact hX.comp_clm K.orthogonalProjection
