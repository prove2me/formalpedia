-- Prove2me | solution 1 for GroundTheory.ProfCoh.iCycles_cocycleOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:32:41.998881+00:00
-- url     : https://prove2.me/submissions/adb7c3e6-cd14-48a2-9be9-ae1bfd9fce17

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
import Theorems.hex_62.hex_1b.Thm_GroundTheory_ProfCoh_exists_iCycles_eq_of_d_eq_zero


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
variable {k G : Type u} [CommRing k] [Group G]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {B : Rep.{u} k H}
  [IsDiscreteRep B]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (v : locallyConstantCochains B n)
    (hv : ((cochainsComplex B).d n (n + 1)).hom v = 0) :
    ((cochainsComplex B).iCycles n).hom (cocycleOf n v hv) = v :=
  Classical.choose_spec (exists_iCycles_eq_of_d_eq_zero (cochainsComplex B) n v hv)
end GroundTheory.ProfCoh
