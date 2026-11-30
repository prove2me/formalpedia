-- Prove2me | Theorems.hex_40.hex_95.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightLowerBound_of_leaves_e4aa9edac6ec
-- name    : P2M_GroundTheory_Heights__Heights_ChowHeightLowerBound_of_leaves_e4aa9edac6ec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T13:10:20.256385+00:00
-- url     : https://prove2.me/theorems/4095251e-7efb-448b-bba8-6804b81e272c
-- title:
--   P2 M Ground Theory Heights  Heights Chow Height Lower Bound of leaves e4aa9edac6ec: P2 M Ground Theory Heights  Heights Chow Height Lower Bound of leaves e4aa9edac6ec
-- statement:
--   The P2 M Ground Theory Heights  Heights Chow Height Lower Bound of leaves e4aa9edac6ec construction uses the P2 M Ground Theory Heights  Heights Chow Height Lower Bound of leaves e4aa9edac6ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/OfLeaves.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/OfLeaves.lean#L46-L53

import Mathlib
import Definitions.hex_e0.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_RenameProdMapMul
import Definitions.hex_ba.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SphereMean
import Definitions.hex_3f.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LogGaussNormSupportFinite
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_52.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_MahlerMul
import Definitions.hex_c7.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_HeightMul
import Definitions.hex_51.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LineInhabitant
import Definitions.hex_11.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LowerBoundConditional
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_5a.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeLogBound
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_14.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PCharacterised
import Definitions.hex_31.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_OfLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights

theorem P2M_GroundTheory_Heights__Heights_ChowHeightLowerBound_of_leaves_e4aa9edac6ec (hV : ChowFormSectionVertical.Statement)
    (hA : MahlerSection.Statement) (hS : ChowFormSection.Statement)
    (hB : ChowFormBaseChange.Statement) (hAv : BaseChangeAvoid.Statement)
    (hMass : ConeIntegralMass.Statement) (hFin : ConeBallFinite.Statement)
    (hInt : ConeFsLogIntegrable.Statement) (hNull : ConeHyperplaneNull.Statement) :
    ChowHeightLowerBound.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowHeightLowerBound».«of_leaves» := P2M_GroundTheory_Heights__Heights_ChowHeightLowerBound_of_leaves_e4aa9edac6ec
