-- Prove2me | solution 1 for GroundTheory.ProfCoh.cocycleOneApplyG_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:35:25.301143+00:00
-- url     : https://prove2.me/submissions/1ee28499-4be0-488c-85a5-06f9928a5caf

import Mathlib
import Definitions.hex_b2.hex_87.Def_GroundTheory_TateCohomology_ConjAction
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Theorems.hex_9d.hex_91.Thm_GroundTheory_ProfCoh_cochainsComplex_d_one_eq_zero_iff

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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (y : cocycles A 1) (a b : G) :
    cocycleOneApplyG A y (a * b) = cocycleOneApplyG A y a + A.ρ a (cocycleOneApplyG A y b) :=
  (cochainsComplex_d_one_eq_zero_iff A _).1 (iCycles_d_apply _ 1 2 y) a b
end GroundTheory.ProfCoh
