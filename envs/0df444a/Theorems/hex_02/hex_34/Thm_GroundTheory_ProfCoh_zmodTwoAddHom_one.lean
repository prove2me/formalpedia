-- Prove2me | Theorems.hex_02.hex_34.Thm_GroundTheory_ProfCoh_zmodTwoAddHom_one
-- name    : GroundTheory.ProfCoh.zmodTwoAddHom_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:41:12.423466+00:00
-- url     : https://prove2.me/theorems/02342419-557d-5387-8000-7930bea3d383
-- title:
--   Prof Coh: zmod Two Add Hom one
-- statement:
--   The Prof Coh construction uses the zmod Two Add Hom one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/VanishingIndex.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/VanishingIndex.lean#L73-L76

import Mathlib
import Definitions.hex_c4.hex_57.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingCriterion
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_ef.hex_6c.Def_GroundTheory_ProfiniteCohomology_RealPlaces_VanishingIndex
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
attribute [local instance 2000] Rep.hV2
variable {W : Type u} [Group W]

theorem GroundTheory.ProfCoh.zmodTwoAddHom_one {N : Type*} [AddCommGroup N] (m : N) (hm : 2 • m = 0) :
    zmodTwoAddHom m hm 1 = m := by sorry
