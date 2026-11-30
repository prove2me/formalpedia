-- Prove2me | Theorems.hex_05.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoLocallyUniformlyOn_of_nhds_ec2b01193383
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoLocallyUniformlyOn_of_nhds_ec2b01193383
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:05.488493+00:00
-- url     : https://prove2.me/theorems/057df2b0-b1fc-5ce0-9d67-c067b7e58926
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback tendsto Locally Uniformly On of nhds ec2b01193383: P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback tendsto Locally Uniformly On of nhds ec2b01193383 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback tendsto Locally Uniformly On of nhds ec2b01193383 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TendstoLocallyUniformlyOnOfNhds.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TendstoLocallyUniformlyOnOfNhds.lean#L44-L49

import Mathlib
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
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
open Filter Topology Set ContinuousLinearMap
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas HoloMap)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoLocallyUniformlyOn_of_nhds_ec2b01193383 {α β ι : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α}
    (h : ∀ x ∈ s, ∃ N ∈ 𝓝 x, TendstoUniformlyOn F f p N) : TendstoLocallyUniformlyOn F f p s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«C2ConvergencePullback».«tendstoLocallyUniformlyOn_of_nhds» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoLocallyUniformlyOn_of_nhds_ec2b01193383
