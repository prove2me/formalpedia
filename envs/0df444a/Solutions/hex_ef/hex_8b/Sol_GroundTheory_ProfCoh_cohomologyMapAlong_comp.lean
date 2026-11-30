-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMapAlong_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:05:34.839916+00:00
-- url     : https://prove2.me/submissions/53c65a6f-bb17-4e0f-83bc-298565374acc

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Theorems.hex_c1.hex_aa.Thm_GroundTheory_ProfCoh_cochainsMapAlong_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GroundTheory.ProfCoh.cochainsMapAlong_comp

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
namespace GroundTheory.ProfCoh
theorem _root_.solution {C : Rep.{u} k K} [IsDiscreteRep C] (ψ : K →* H) (hψ : Continuous ψ)
    (g : Rep.res ψ B ⟶ C) (n : ℕ) :
    cohomologyMapAlong (φ.comp ψ) (hφ.comp hψ) ((Rep.resFunctor ψ).map f ≫ g) n =
      cohomologyMapAlong φ hφ f n ≫ cohomologyMapAlong ψ hψ g n := by
  rw [cohomologyMapAlong, cochainsMapAlong_comp, HomologicalComplex.homologyMap_comp]
  rfl
end GroundTheory.ProfCoh
