-- Prove2me | Theorems.hex_06.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_sub_const_cfa5cc67802c
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_sub_const_cfa5cc67802c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:49:02.201061+00:00
-- url     : https://prove2.me/theorems/06b326e4-cb1d-5357-9ecf-47e4c54e8462
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tendsto C2 On sub const cfa5cc67802c: P2 M Ground Theory Heights  Heights Analytic Limit Tendsto C2 On sub const cfa5cc67802c
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tendsto C2 On sub const cfa5cc67802c construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tendsto C2 On sub const cfa5cc67802c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L47-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L47-L62

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax Mollifier)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errE errorWithLinear ell)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_sub_const_cfa5cc67802c {G : ℝ → E → ℝ} {f : E → ℝ} {K : Set E} {a : ℝ → ℝ}
    (h : TendstoC2On G f K) (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) :
    TendstoC2On (fun t y => G t y - a t) f K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TendstoC2On».«sub_const» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_sub_const_cfa5cc67802c
