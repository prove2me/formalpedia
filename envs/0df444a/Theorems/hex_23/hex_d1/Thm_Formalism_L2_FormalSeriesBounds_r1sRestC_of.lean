-- Prove2me | Theorems.hex_23.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_r1sRestC_of
-- name    : Formalism.L2.FormalSeriesBounds.r1sRestC_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:33:22.742843+00:00
-- url     : https://prove2.me/theorems/23d193be-dbb8-50e9-9c5d-ac3f3abffda4
-- title:
--   Formal Series Bounds: r1s Rest C of
-- statement:
--   The Formal Series Bounds construction uses the r1s Rest C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AlongCvSmul.lean#L122-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AlongCvSmul.lean#L122-L300

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
import Definitions.hex_e9.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_TripleSubstSecondCoordinate
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_39.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AlongCvSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open SelfConjCharts MaximalIdealCongruence MvPowerSeries

theorem Formalism.L2.FormalSeriesBounds.r1sRestC_of (hFr : PowerSeriesFrobeniusCongruence) (hRo : RootsOfUnityProductCongruence) (hEx : ExpLowOrderTruncation) (hHL : GaugeLeadingTermLinear) (hHR : GaugeRescalingSymmetry)
    (hHI : IntegralUnitFamilies) (hGe : GenericPointUnitCongruence) : MixedCoefficientClosed := by sorry
