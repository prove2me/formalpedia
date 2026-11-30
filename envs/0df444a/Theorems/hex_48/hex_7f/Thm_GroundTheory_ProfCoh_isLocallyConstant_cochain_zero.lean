-- Prove2me | Theorems.hex_48.hex_7f.Thm_GroundTheory_ProfCoh_isLocallyConstant_cochain_zero
-- name    : GroundTheory.ProfCoh.isLocallyConstant_cochain_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:54:35.518055+00:00
-- url     : https://prove2.me/theorems/487f5d54-a7a8-4f91-bf65-285950dd8340
-- title:
--   Prof Coh: is Locally Constant cochain zero
-- statement:
--   The Prof Coh construction uses the is Locally Constant cochain zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/DegreeOne.lean#L45-L48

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
variable (A : Rep.{u} k G) [IsDiscreteRep A]
omit [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.isLocallyConstant_cochain_zero (w : (Fin 0 → G) → A) : IsLocallyConstant w := by sorry
