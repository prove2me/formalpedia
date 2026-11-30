-- Prove2me | solution 1 for GroundTheory.ProfCoh.transgression_cohomologyResInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:04:27.767876+00:00
-- url     : https://prove2.me/submissions/069614ec-2aef-4368-aa74-8feb2628a3a9

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
import Theorems.hex_6a.hex_38.Thm_GroundTheory_ProfCoh_isTransgression_cohomologyRes
import Theorems.hex_e5.hex_f4.Thm_GroundTheory_ProfCoh_transgression_eq_iff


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
variable [CompactSpace G] [TotallyDisconnectedSpace G] (hN : IsClosed (N : Set G))
namespace GroundTheory.ProfCoh
theorem _root_.solution (h : cohomology A 1) :
    transgression A N hN (cohomologyResInv A N h) = 0 :=
  (transgression_eq_iff A N hN _ 0).2 (isTransgression_cohomologyRes A N h)
end GroundTheory.ProfCoh
