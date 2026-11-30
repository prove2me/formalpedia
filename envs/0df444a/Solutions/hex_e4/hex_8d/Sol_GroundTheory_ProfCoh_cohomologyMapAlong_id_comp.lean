-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMapAlong_id_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:04:37.085469+00:00
-- url     : https://prove2.me/submissions/1c4df726-e2de-44a8-8b19-c1ca6f9d49f9

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Theorems.hex_d9.hex_54.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GroundTheory.ProfCoh.cochainsMapAlong_id_comp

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
theorem _root_.solution {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
    [IsDiscreteRep C] (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) :
    cohomologyMapAlong (MonoidHom.id G) continuous_id (f ≫ g) n =
      cohomologyMapAlong (MonoidHom.id G) continuous_id f n ≫
        cohomologyMapAlong (MonoidHom.id G) continuous_id g n := by
  rw [cohomologyMapAlong, cochainsMapAlong_id_comp, HomologicalComplex.homologyMap_comp]
  rfl
end GroundTheory.ProfCoh
