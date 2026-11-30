-- Prove2me | Theorems.hex_43.hex_40.Thm_ReciprocityTheory_L2DbarEstimates_ChartWirtingerDerivatives_chart_mem_target
-- name    : ReciprocityTheory.L2DbarEstimates.ChartWirtingerDerivatives.chart_mem_target
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:48:34.322802+00:00
-- url     : https://prove2.me/theorems/43405a5b-13ba-410c-96b5-fbc1091aa404
-- title:
--   Chart Wirtinger Derivatives: chart mem target
-- statement:
--   The Chart Wirtinger Derivatives construction uses the chart mem target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/ChartDerivatives/DifferentiableAtChart.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/ChartDerivatives/DifferentiableAtChart.lean#L26-L30

import Definitions.hex_05.hex_52.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ChartSymmEventuallyEq
import Definitions.hex_f4.hex_90.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_DifferentiableAtChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
open ReciprocityTheory.L2DbarEstimates.ChartWirtingerDerivatives
open Filter Topology Set
open scoped ContDiff
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.ChartWirtingerDerivatives.chart_mem_target {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n)
    (e : OpenPartialHomeomorph M (V n)) (he : IsChart n z e) (x : M) (hx : x ∈ e.source) :
    z x ∈ e.target := by sorry
