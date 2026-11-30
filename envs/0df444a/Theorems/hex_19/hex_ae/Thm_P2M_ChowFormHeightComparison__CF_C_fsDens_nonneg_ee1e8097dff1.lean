-- Prove2me | Theorems.hex_19.hex_ae.Thm_P2M_ChowFormHeightComparison__CF_C_fsDens_nonneg_ee1e8097dff1
-- name    : P2M_ChowFormHeightComparison__CF_C_fsDens_nonneg_ee1e8097dff1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:52:38.427052+00:00
-- url     : https://prove2.me/theorems/19ae47d4-67ce-4f99-b379-f1040a5403ab
-- title:
--   P2 M Chow Form Height Comparison  CF C fs Dens nonneg ee1e8097dff1: P2 M Chow Form Height Comparison  CF C fs Dens nonneg ee1e8097dff1
-- statement:
--   The P2 M Chow Form Height Comparison  CF C fs Dens nonneg ee1e8097dff1 construction uses the P2 M Chow Form Height Comparison  CF C fs Dens nonneg ee1e8097dff1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralBallPow.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/IntegralBallPow.lean#L69-L70

import Definitions.hex_84.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapArea
import Definitions.hex_df.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapAreaOne
import Definitions.hex_1a.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInj
import Definitions.hex_2c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInjSet
import Definitions.hex_b9.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaLocal
import Definitions.hex_86.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartGramMA
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_97.hex_68.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralBallPow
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

theorem P2M_ChowFormHeightComparison__CF_C_fsDens_nonneg_ee1e8097dff1 {e n : ℕ} (v : (Fin e → ℂ) → (Fin n → ℂ)) (x : Fin e → ℂ) : 0 ≤ fsDens v x := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«fsDens_nonneg» := P2M_ChowFormHeightComparison__CF_C_fsDens_nonneg_ee1e8097dff1
