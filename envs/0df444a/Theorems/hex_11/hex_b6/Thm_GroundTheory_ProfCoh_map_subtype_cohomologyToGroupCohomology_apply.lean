-- Prove2me | Theorems.hex_11.hex_b6.Thm_GroundTheory_ProfCoh_map_subtype_cohomologyToGroupCohomology_apply
-- name    : GroundTheory.ProfCoh.map_subtype_cohomologyToGroupCohomology_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:51:04.915235+00:00
-- url     : https://prove2.me/theorems/11b6d206-4791-5bca-91b2-b2c93aacd8dd
-- title:
--   Prof Coh: map subtype cohomology To Group Cohomology apply
-- statement:
--   The Prof Coh construction uses the map subtype cohomology To Group Cohomology apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L116-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L116-L122

import Mathlib
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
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
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]

theorem GroundTheory.ProfCoh.map_subtype_cohomologyToGroupCohomology_apply (n : ℕ) (h : cohomology A n) :
    (groupCohomology.map N.subtype (𝟙 _) n).hom ((cohomologyToGroupCohomology A n).hom h) =
      (cohomologyToGroupCohomology (Rep.res N.subtype A) n).hom ((cohomologyRes A N n).hom h) := by sorry
