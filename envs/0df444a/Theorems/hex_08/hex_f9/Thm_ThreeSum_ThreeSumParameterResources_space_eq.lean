-- Prove2me | Theorems.hex_08.hex_f9.Thm_ThreeSum_ThreeSumParameterResources_space_eq
-- name    : ThreeSum.ThreeSumParameterResources.space_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:59:22.369836+00:00
-- url     : https://prove2.me/theorems/08f9ddd1-ad3c-4584-bcba-b8951527caf0
-- title:
--   Three Sum Parameter Resources: space eq
-- statement:
--   The Three Sum Parameter Resources construction uses the space eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/ThreeSumParameterResources.lean#L75-L78
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/ThreeSumParameterResources.lean#L75-L78

import Definitions.hex_32.hex_5b.Def_Submission_ThreeSum_LightParameterInit
import Definitions.hex_b9.hex_15.Def_Submission_ThreeSum_EncodedColorPrimeResources
import Definitions.hex_dd.hex_18.Def_Submission_ThreeSum_ThreeSumParameterResources
import Theorems.hex_6e.hex_56.Thm_ThreeSum_EncodedColorPrimeCosts_space_eq
import Theorems.hex_ac.hex_f7.Thm_ThreeSum_LightBandRawAResources_space_eq
set_option autoImplicit false
open ThreeSum ThreeSum.ThreeSumParameterResources
open Light Scales BandScales LocalCoverBounds EncodedColorResources StageBounds
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

theorem ThreeSum.ThreeSumParameterResources.space_eq (dst n : ℕ) :
    LightParameterInit.space (work dst) n = dst + cells n := by sorry
