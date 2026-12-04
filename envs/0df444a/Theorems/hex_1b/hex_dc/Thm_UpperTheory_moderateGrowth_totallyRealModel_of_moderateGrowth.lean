-- Prove2me | Theorems.hex_1b.hex_dc.Thm_UpperTheory_moderateGrowth_totallyRealModel_of_moderateGrowth
-- name    : UpperTheory.moderateGrowth_totallyRealModel_of_moderateGrowth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:46.918952+00:00
-- url     : https://prove2.me/theorems/1bdcb08f-2cb2-5dd0-82e8-04d7e0f4aa0f
-- title:
--   Upper Theory: moderate Growth totally Real Model of moderate Growth
-- statement:
--   The Upper Theory construction uses the moderate Growth totally Real Model of moderate Growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ModerateGrowthTotallyRealModelOfModerateGrowth.lean#L45-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ModerateGrowthTotallyRealModelOfModerateGrowth.lean#L45-L65

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_e7.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdelicHeightGeArchOpNorm
import Definitions.hex_d3.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelSetInterTranslateFinite
import Definitions.hex_f8.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelSetHeightBound
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ModerateGrowthTotallyRealModelOfModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb

theorem UpperTheory.moderateGrowth_totallyRealModel_of_moderateGrowth :
    UpperTheory.V.Fb.GrowthTo := by sorry
