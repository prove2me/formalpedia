-- Prove2me | Theorems.hex_04.hex_3b.Thm_GlobalTheory_ChartGraph_sqrt_sum_norm_sq_eq
-- name    : GlobalTheory.ChartGraph.sqrt_sum_norm_sq_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:58:52.663306+00:00
-- url     : https://prove2.me/theorems/043b4520-edb9-5326-8381-4280059fd64e
-- title:
--   Chart Graph: sqrt sum norm sq eq
-- statement:
--   The Chart Graph construction uses the sqrt sum norm sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartGraphCoordinatesOpNormLeOfSmall.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartGraphCoordinatesOpNormLeOfSmall.lean#L30-L32

import Mathlib
import Definitions.hex_30.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBottomLeftBlock
import Definitions.hex_b7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFirstColumnsEqGraphTimesTopBlock
import Definitions.hex_0d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartGraphCoordinatesOpNormLeOfSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ChartGraph
open GlobalTheory GlobalTheory.ChartGraph
open Matrix

theorem GlobalTheory.ChartGraph.sqrt_sum_norm_sq_eq {n : ℕ} (x : Fin n → ℂ) :
    Real.sqrt (∑ i, ‖x i‖ ^ 2) = ‖WithLp.toLp 2 x‖ := by sorry
