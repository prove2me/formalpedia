-- Prove2me | Theorems.hex_08.hex_5d.Thm_UpperTheory_GalS_AwayRepN_congr
-- name    : UpperTheory.GalS.AwayRepN.congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:02:06.625405+00:00
-- url     : https://prove2.me/theorems/085dcc94-41fb-5273-9fdd-4928f9ad119b
-- title:
--   Away Rep N: congr
-- statement:
--   The Away Rep N construction uses the congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AlAwayRepcongr.lean#L3-L3
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AlAwayRepcongr.lean#L3-L3

import Definitions.hex_1b.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_EtaPiece
import Definitions.hex_8a.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AlAwayRepcongr
import Theorems.hex_a9.hex_2d.Thm_GlobalTheory_BCGal_AwayRep_congr
import Theorems.hex_7e.hex_22.Thm_GlobalTheory_BCGal_awayRepN_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.GalS.AwayRepN.congr : type_of% (@GlobalTheory.BCGal.awayRepN_congr) := by sorry
