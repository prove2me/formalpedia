-- Prove2me | Theorems.hex_0e.hex_d8.Thm_GroundTheory_ProfCoh_DualityHypotheses_t_cohomologyCores_openSubgroupOf
-- name    : GroundTheory.ProfCoh.DualityHypotheses.t_cohomologyCores_openSubgroupOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:34:33.616233+00:00
-- url     : https://prove2.me/theorems/0ed818ce-9c92-54a3-85d8-1efbc5413a77
-- title:
--   Duality Hypotheses: t cohomology Cores open Subgroup Of
-- statement:
--   The Duality Hypotheses construction uses the t cohomology Cores open Subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L91-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L91-L106

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : ℕ} {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
open GroundTheory.ProfCoh.DualityHypotheses
variable (H : DualityHypotheses n D)
include H

theorem GroundTheory.ProfCoh.DualityHypotheses.t_cohomologyCores_openSubgroupOf (U V : OpenSubgroup G) (hVU : V ≤ U)
    (z : cohomology (Rep.res (openSubgroupOf U V : Subgroup (U : Subgroup G)).subtype
      (Rep.res (U : Subgroup G).subtype D)) 2) :
    H.t U ((cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype D) 2).hom z) =
      H.t V ((fromSubgroupOf hVU D 2).hom z) := by sorry
