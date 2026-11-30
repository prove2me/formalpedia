-- Prove2me | Theorems.hex_00.hex_10.Thm_GroundTheory_ProfCoh_cocycleOneApply_cocyclesMapAlong
-- name    : GroundTheory.ProfCoh.cocycleOneApply_cocyclesMapAlong
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:42:56.627207+00:00
-- url     : https://prove2.me/theorems/0010a059-d021-5690-b6a0-bf5fd94c26b2
-- title:
--   Prof Coh: cocycle One Apply cocycles Map Along
-- statement:
--   The Prof Coh construction uses the cocycle One Apply cocycles Map Along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/FiveTerm.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/FiveTerm.lean#L24-L28

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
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

theorem GroundTheory.ProfCoh.cocycleOneApply_cocyclesMapAlong (y : cocycles A 1) (n : N) :
    cocycleOneApply A N ((cocyclesMapAlong N.subtype (continuous_subgroup_subtype N) (𝟙 _) 1).hom y)
      n = cocycleOneApplyG A y n := by sorry
