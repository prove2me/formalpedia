-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:32:04.419444+00:00
-- url     : https://prove2.me/submissions/7240741e-67e5-4c74-af5f-387842133ac6

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Theorems.hex_f7.hex_ab.Thm_P2M_GroundTheory_ProfCoh_cohomology__cohomologyMapAlong_3e9475dce34d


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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory groupCohomology
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable {A : Rep.{u} k G} [IsDiscreteRep A] {p : ℕ}
variable {B : Rep.{u} k H} [IsDiscreteRep B] (φ : H →* G) (hφ : Continuous φ)
  (f : Rep.res φ A ⟶ B)
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : cocycles A p) :
    cohomologyMapAlong φ hφ f p (cohomologyπ A p x) =
      cohomologyπ B p (cocyclesMapAlong φ hφ f p x) :=
  ConcreteCategory.congr_hom (cohomologyπ_cohomologyMapAlong φ hφ f p) x
end GroundTheory.ProfCoh
