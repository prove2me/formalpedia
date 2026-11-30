-- Prove2me | Theorems.hex_1b.hex_be.Thm_GroundTheory_ProfCoh_isTransgression_transgression
-- name    : GroundTheory.ProfCoh.isTransgression_transgression
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:43:14.581576+00:00
-- url     : https://prove2.me/theorems/1bbece23-aca8-475b-b480-a35885c2c84f
-- title:
--   Prof Coh: is Transgression transgression
-- statement:
--   The Prof Coh construction uses the is Transgression transgression property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Transgression.lean#L341-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Transgression.lean#L341-L343

import Mathlib
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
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
variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.isTransgression_transgression (hN : IsClosed (N : Set G))
    (h : cohomologyConjInvariants A N 1) : IsTransgression A N h (transgression A N hN h) := by sorry
