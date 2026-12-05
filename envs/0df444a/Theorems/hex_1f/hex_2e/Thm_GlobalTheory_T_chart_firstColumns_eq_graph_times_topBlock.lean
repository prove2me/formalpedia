-- Prove2me | Theorems.hex_1f.hex_2e.Thm_GlobalTheory_T_chart_firstColumns_eq_graph_times_topBlock
-- name    : GlobalTheory.T.chart_firstColumns_eq_graph_times_topBlock
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:25:07.017943+00:00
-- url     : https://prove2.me/theorems/1f2edb80-012f-543a-aa76-c440b159e88e
-- title:
--   T: chart first Columns eq graph times top Block
-- statement:
--   The T construction uses the chart first Columns eq graph times top Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartFirstColumnsEqGraphTimesTopBlockStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartFirstColumnsEqGraphTimesTopBlockStatement.lean#L7-L11

import Mathlib
import Definitions.hex_b7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFirstColumnsEqGraphTimesTopBlock
import Mathlib
import Definitions.hex_30.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartBottomLeftBlock
import Definitions.hex_de.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFirstColumnsEqGraphTimesTopBlockStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ChartGraph
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chart_firstColumns_eq_graph_times_topBlock : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x : Frame X.Ψ r)
    (z : V (nd X)) (τ : X.Ψ), (chartMatrixTopBlock X z τ).det = 1 ∧ ∀ a : Fin X.p0,
    col (mat (cpt X x z) τ) (Fin.castLE X.p0_le a) =
      ∑ c : Fin X.p0, chartMatrixTopBlock X z τ c a • col (mat (X.xZ x (graphCoord X z)) τ) (Fin.castLE X.p0_le c) := by sorry
