-- Prove2me | Theorems.hex_45.hex_b4.Thm_P2M_ChowFormHeightComparison__CF_C_lintegral_line_1e8700a98b52
-- name    : P2M_ChowFormHeightComparison__CF_C_lintegral_line_1e8700a98b52
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:36:28.924985+00:00
-- url     : https://prove2.me/theorems/45b47e62-627a-4426-8c93-212e9116f24b
-- title:
--   P2 M Chow Form Height Comparison  CF C lintegral line 1e8700a98b52: P2 M Chow Form Height Comparison  CF C lintegral line 1e8700a98b52
-- statement:
--   The P2 M Chow Form Height Comparison  CF C lintegral line 1e8700a98b52 construction uses the P2 M Chow Form Height Comparison  CF C lintegral line 1e8700a98b52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralBallPow.lean#L138-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralBallPow.lean#L138-L170

import Definitions.hex_84.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapArea
import Definitions.hex_df.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapAreaOne
import Definitions.hex_1a.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInj
import Definitions.hex_2c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInjSet
import Definitions.hex_b9.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaLocal
import Definitions.hex_86.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartGramMA
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_97.hex_68.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralBallPow
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.Heights₂.Heights Metric Set Filter Topology Matrix
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb bas)
open ReciprocityTheory.ChartRestriction.G.Geo (cxHessian maDensity)
open scoped ENNReal ComplexOrder
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C

theorem P2M_ChowFormHeightComparison__CF_C_lintegral_line_1e8700a98b52 {e n : ℕ} {F : EuclideanSpace ℂ (Fin n) → ℝ≥0∞} (hF : ∀ t : ℂ, t ≠ 0 → ∀ x, F (t • x) = F x)
    {w : EuclideanSpace ℂ (Fin n)} (hw : w ≠ 0) {G : ℝ} (hG : 0 ≤ G) :
    ∫⁻ t : ℂ, (ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator F (t • w) * ENNReal.ofReal (‖t‖ ^ (2 * e) * G) =
      ENNReal.ofReal (Real.pi ^ (e + 1) / ((e + 1).factorial : ℝ)) *
        (F w * ENNReal.ofReal ((e.factorial : ℝ) / Real.pi ^ e * G / ‖w‖ ^ (2 * (e + 1)))) := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«lintegral_line» := P2M_ChowFormHeightComparison__CF_C_lintegral_line_1e8700a98b52
