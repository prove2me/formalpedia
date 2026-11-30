-- Prove2me | Theorems.hex_3a.hex_04.Thm_GroundTheory_ProfCoh_mem_range_cohomologyInfl_two_iff
-- name    : GroundTheory.ProfCoh.mem_range_cohomologyInfl_two_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:44:29.913514+00:00
-- url     : https://prove2.me/theorems/3a04d069-f7fd-5a06-b7d1-cd7c8f8dc88e
-- title:
--   Prof Coh: mem range cohomology Infl two iff
-- statement:
--   The Prof Coh construction uses the mem range cohomology Infl two iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L67-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L67-L83

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u} k G) [IsDiscreteRep A] {U V : Subgroup G} (hU : IsOpen (U : Set G))
  (hV : IsOpen (V : Set G)) (hVU : V ≤ U) [(V.subgroupOf U).Normal]
include hU hV

theorem GroundTheory.ProfCoh.mem_range_cohomologyInfl_two_iff (h1 : IsZero (cohomology (Rep.res V.subtype A) 1))
    (x : cohomology (Rep.res U.subtype A) 2) :
    (∃ y, (cohomologyInfl (Rep.res U.subtype A) (V.subgroupOf U) 2).hom y = x) ↔
      (cohomologyResLE A hVU 2).hom x = 0 := by sorry
