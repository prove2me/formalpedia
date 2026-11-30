-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_707e785ea34b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:31:38.407648+00:00
-- url     : https://prove2.me/submissions/de3b47af-962d-4a68-91a9-e371f337ac97

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles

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
    cochainOf B (cocycleι B p (HomologicalComplex.cyclesMap (cochainsMap f) p x)) =
      fun g => f.hom (cochainOf A (cocycleι A p x) g) :=
  congrArg (fun ψ => cochainOf B (ψ.hom x)) (HomologicalComplex.cyclesMap_i (cochainsMap f) p)
end GroundTheory.ProfCoh
