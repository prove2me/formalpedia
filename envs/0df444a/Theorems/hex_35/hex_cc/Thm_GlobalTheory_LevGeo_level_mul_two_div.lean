-- Prove2me | Theorems.hex_35.hex_cc.Thm_GlobalTheory_LevGeo_level_mul_two_div
-- name    : GlobalTheory.LevGeo.level_mul_two_div
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:03:06.648011+00:00
-- url     : https://prove2.me/theorems/35ccf52f-8010-5e98-8842-614c92965442
-- title:
--   Lev Geo: level mul two div
-- statement:
--   The Lev Geo construction uses the level mul two div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualDataTransvectionPrincipalLevel.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualDataTransvectionPrincipalLevel.lean#L52-L58

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_84.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRankOneCuspLatticeDataOfPrincipal
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsIntegralLevelMulKappa
import Definitions.hex_09.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelArithmeticGroupsContainCongruenceStatement
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_b3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundCmFrameNonvanishingStatement
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_38.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualDataTransvectionPrincipalLevel
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.LevGeo

theorem GlobalTheory.LevGeo.level_mul_two_div (m n d : ℝ) (hn : 0 < n) (hd : 0 < d) :
    m * (n * d) * (2 * (1 / (n * Real.sqrt d))) = 2 * m * Real.sqrt d := by sorry
