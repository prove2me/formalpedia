-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesULiftInt_b48071c25e42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:42.69371+00:00
-- url     : https://prove2.me/submissions/0821157a-bdb5-45fb-b069-d17a5324e962

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_IntScalars
import Definitions.hex_f5.hex_fd.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolBridge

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
open CategoryTheory Limits groupCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (z : _root_.GroundTheory.ProfCoh.cocycles A n) :
    cochainOf (uliftIntToIntRep A) (cocycleι (uliftIntToIntRep A) n (cocyclesULiftInt A z)) =
      cochainOf A (cocycleι A n z) :=
  congrArg (cochainOf (uliftIntToIntRep A)) ((cochainsComplex (uliftIntToIntRep A)).i_cyclesMk _ _ _ _)
end GroundTheory.ProfCoh
