-- Prove2me | solution 1 for GroundTheory.ProfCoh.tgCochain_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:38:47.535168+00:00
-- url     : https://prove2.me/submissions/14e618fe-0c20-4d30-a7c0-5401eb5f2943

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
import Theorems.hex_04.hex_e9.Thm_GroundTheory_ProfCoh_cochainsMapAlong_mk_injective
import Theorems.hex_26.hex_11.Thm_GroundTheory_ProfCoh_cochainsMapAlong_tgCochain
import Theorems.hex_3c.hex_d8.Thm_GroundTheory_ProfCoh_cochainsComplex_d_d_apply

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
variable [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep.{u} k G) [IsDiscreteRep A]
  (N : Subgroup G) [N.Normal]
variable {A N} {x : N → A} {y : G → A}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hx : IsCocycleOne A N x) (hy : IsTgLift A N x y) (hyc : IsLocallyConstant y) :
    ((cochainsComplex (A.quotientToInvariants N)).d 2 (2 + 1)).hom (tgCochain hx hy hyc) = 0 := by
  apply cochainsMapAlong_mk_injective A N 3
  rw [map_zero]
  refine (hom_f_d_apply _ 2 3 _).trans ?_
  rw [cochainsMapAlong_tgCochain]
  exact cochainsComplex_d_d_apply 1 2 3 _
end GroundTheory.ProfCoh
