-- Prove2me | Theorems.hex_25.hex_0f.Thm_GlobalTheory_GoodDepth_numOf_sizes_le
-- name    : GlobalTheory.GoodDepth.numOf_sizes_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:51:57.956483+00:00
-- url     : https://prove2.me/theorems/250f9ceb-aefb-5339-9228-9647e2cac5d3
-- title:
--   Good Depth: num Of sizes le
-- statement:
--   The Good Depth construction uses the num Of sizes le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DepthLeafGoodPrimesOfPointData.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DepthLeafGoodPrimesOfPointData.lean#L18-L40

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIntegralChartIntegralFramedPointStatement
import Definitions.hex_34.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FirstRowsBoundAndSizesBoundsStatement
import Definitions.hex_86.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthTableGoodPrimeLeafStatement
import Definitions.hex_4f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GoodPrimeWeightHypothesesOfDepthParametersStatement
import Definitions.hex_13.hex_38.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlacesMatchCmTypeFrobeniusOfParametersStatement
import Definitions.hex_e8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegreeStatement
import Definitions.hex_29.hex_10.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthLeafGoodPrimesOfPointData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth GlobalTheory.RunDepth
open GlobalTheory GlobalTheory.GoodDepth

theorem GlobalTheory.GoodDepth.numOf_sizes_le (D : D7) (L : SizeData₂ D) (hk : (1 : ℝ) ≤ D.R.k) (hm : (1 : ℝ) ≤ D.R.m) :
    (numOf D L).Sc + (numOf D L).eta ≤ L.Sc + L.etaSz := by sorry
