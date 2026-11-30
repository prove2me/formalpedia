-- Prove2me | solution 1 for norm_starProjection_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:25:01.109303+00:00
-- url     : https://prove2.me/submissions/027a6314-3e1c-411f-8b49-55de4521ed61

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem solution (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    ‖K.starProjection‖ ≤ 1 := by
  exact Submodule.starProjection_norm_le K
