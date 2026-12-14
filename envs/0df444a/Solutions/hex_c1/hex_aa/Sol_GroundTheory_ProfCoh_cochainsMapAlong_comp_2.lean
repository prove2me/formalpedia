-- Prove2me | solution 2 for GroundTheory.ProfCoh.cochainsMapAlong_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:00:48.517479+00:00
-- url     : https://prove2.me/submissions/e5b254ee-ad8d-4210-99e3-1a4e871bdc07

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
  (φ : H →* G) (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)
theorem solution {C : Rep.{u} k K} [IsDiscreteRep C] (ψ : K →* H) (hψ : Continuous ψ)
    (g : Rep.res ψ B ⟶ C) :
    cochainsMapAlong (φ.comp ψ) (hφ.comp hψ) ((Rep.resFunctor ψ).map f ≫ g) =
      cochainsMapAlong φ hφ f ≫ cochainsMapAlong ψ hψ g := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold cochainsMapAlong; try unfold comp; try unfold Rep.resFunctor; first | fun_prop | continuity | measurability | simp_all | aesop)
