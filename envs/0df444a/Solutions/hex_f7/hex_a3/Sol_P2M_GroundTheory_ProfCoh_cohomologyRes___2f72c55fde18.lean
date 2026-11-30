-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomologyRes___2f72c55fde18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:43:46.142654+00:00
-- url     : https://prove2.me/submissions/f7636f0a-bb3f-4d18-95d0-a35dc2c79f55

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm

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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (y : cocycles A 1) :
    (cohomologyRes A N 1).hom ((cohomologyπ A 1).hom y) = (cohomologyπ _ 1).hom
      ((cocyclesMapAlong N.subtype (continuous_subgroup_subtype N) (𝟙 _) 1).hom y) := by
  rw [cohomologyRes, cohomologyMapAlong]
  erw [homologyMap_homologyπ_apply]
  rfl
end GroundTheory.ProfCoh
