-- Prove2me | Theorems.hex_39.hex_a8.Thm_GroundTheory_ProfCoh_PreClassFormation_cohomologyInflQuot_one_injective
-- name    : GroundTheory.ProfCoh.PreClassFormation.cohomologyInflQuot_one_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:53:09.210664+00:00
-- url     : https://prove2.me/theorems/39a8c2ce-09e5-4583-ad30-e8cae10adc4b
-- title:
--   Pre Class Formation: cohomology Infl Quot one injective
-- statement:
--   The Pre Class Formation construction uses the cohomology Infl Quot one injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L142-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L142-L146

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
variable (S : Subgroup (U ⧸ (V : Subgroup G).subgroupOf U))
omit [CompactSpace G] [TotallyDisconnectedSpace G] F
include hVU

theorem GroundTheory.ProfCoh.PreClassFormation.cohomologyInflQuot_one_injective : Function.Injective (cohomologyInflQuot C S 1).hom := by sorry
