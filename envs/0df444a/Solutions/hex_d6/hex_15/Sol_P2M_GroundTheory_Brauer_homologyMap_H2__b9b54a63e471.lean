-- Prove2me | solution 1 for P2M_GroundTheory_Brauer_homologyMap_H2__b9b54a63e471
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:37:55.021536+00:00
-- url     : https://prove2.me/submissions/50320629-5333-4b37-8b53-9fdc8fde1b74

import Mathlib
import Definitions.hex_d9.hex_b5.Def_GroundTheory_Brauer_AbsoluteGalois
import Definitions.hex_02.hex_97.Def_GroundTheory_Brauer_BaseChangeCentralizer
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_40.hex_2f.Def_GroundTheory_Brauer_BaseChangeRestriction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Brauer
open CategoryTheory groupCohomology GroundTheory.ProfCoh
universe u
variable {k : Type u} [CommRing k] {H : Type u} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {B : Rep.{u} k H} [IsDiscreteRep B]
namespace GroundTheory.Brauer
theorem _root_.solution {G : Type u} [Group G] {A : Rep.{u} k G}
    (F : inhomogeneousCochains A ⟶ cochainsComplex B) (c : cocycles₂ A) :
    (HomologicalComplex.homologyMap F 2).hom (H2π A c) =
      (cohomologyπ B 2).hom ((HomologicalComplex.cyclesMap F 2).hom ((isoCocycles₂ A).inv.hom c)) := by
  exact congrArg (fun φ => φ.hom ((isoCocycles₂ A).inv.hom c))
    (HomologicalComplex.homologyπ_naturality F 2)
end GroundTheory.Brauer
