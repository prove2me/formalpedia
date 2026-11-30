-- Prove2me | Theorems.hex_47.hex_68.Thm_GroundTheory_ProfCoh_PreClassFormation_mem_range_cohomologyInfl_two_iff
-- name    : GroundTheory.ProfCoh.PreClassFormation.mem_range_cohomologyInfl_two_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:39:49.963078+00:00
-- url     : https://prove2.me/theorems/47683662-7b91-4e2e-95aa-58e7f6dfc6ea
-- title:
--   Pre Class Formation: mem range cohomology Infl two iff
-- statement:
--   The Pre Class Formation construction uses the mem range cohomology Infl two iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L113-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L113-L117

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
open GroundTheory.ProfCoh.PreClassFormation
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
include F

theorem GroundTheory.ProfCoh.PreClassFormation.mem_range_cohomologyInfl_two_iff (x : H2Open C U) :
    (∃ y, (cohomologyInfl (Rep.res (U : Subgroup G).subtype C)
        ((V : Subgroup G).subgroupOf U) 2).hom y = x) ↔
      (cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom x = 0 := by sorry
