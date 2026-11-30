-- Prove2me | Theorems.hex_38.hex_32.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendstoUniformlyOn_finset_biUnion_dcc418bb0dcf
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendstoUniformlyOn_finset_biUnion_dcc418bb0dcf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:43:02.646247+00:00
-- url     : https://prove2.me/theorems/3832c474-91f7-4fd7-af11-13ec7cd23873
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit tendsto Uniformly On finset bi Union dcc418bb0dcf: P2 M Ground Theory Heights  Heights Analytic Limit tendsto Uniformly On finset bi Union dcc418bb0d
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit tendsto Uniformly On finset bi Union dcc418bb0dcf construction uses the P2 M Ground Theory Heights  Heights Analytic Limit tendsto Uniformly On finset bi Union dcc418bb0dcf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L39-L45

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendstoUniformlyOn_finset_biUnion_dcc418bb0dcf {α β ι κ : Type*} [UniformSpace β] {F : κ → α → β}
    {f : α → β} {p : Filter κ} (T : Finset ι) (S : ι → Set α)
    (h : ∀ i ∈ T, TendstoUniformlyOn F f p (S i)) : TendstoUniformlyOn F f p (⋃ i ∈ T, S i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«tendstoUniformlyOn_finset_biUnion» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendstoUniformlyOn_finset_biUnion_dcc418bb0dcf
