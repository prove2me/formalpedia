-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomologyMap_cohomology__80579e690d8c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:32:14.47352+00:00
-- url     : https://prove2.me/submissions/27d35ea6-9de1-4888-8563-ebf7ed1c5065

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Theorems.hex_e4.hex_5a.Thm_P2M_GroundTheory_ProfCoh_cohomology__comp_cohomologyMap_a7da692661f3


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
variable {B : Rep.{u} k G} [IsDiscreteRep B]
omit [IsTopologicalGroup H]
namespace GroundTheory.ProfCoh
theorem _root_.solution (f : A ⟶ B) (x : cocycles A p) :
    cohomologyMap f p (cohomologyπ A p x) =
      cohomologyπ B p (HomologicalComplex.cyclesMap (cochainsMap f) p x) :=
  ConcreteCategory.congr_hom (cohomologyπ_comp_cohomologyMap f p) x
end GroundTheory.ProfCoh
