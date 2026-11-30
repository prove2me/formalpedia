-- Prove2me | Theorems.hex_25.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_analyticOnNhd_eval_9ab2169428b1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_analyticOnNhd_eval_9ab2169428b1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:22.284133+00:00
-- url     : https://prove2.me/theorems/25b929e7-0f06-5471-b1c8-c39188fd01cb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup analytic On Nhd eval 9ab2169428b1: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup analytic On Nhd eval
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup analytic On Nhd eval 9ab2169428b1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup analytic On Nhd eval 9ab2169428b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L15-L21

import Mathlib
import Definitions.hex_c5.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_30.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionSupBound
import Definitions.hex_65.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionImageSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionImageSup

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_analyticOnNhd_eval_9ab2169428b1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} {V : Set E}
    {g : E → ι → ℂ} (hg : ∀ i, AnalyticOnNhd ℂ (fun w => g w i) V) (f : MvPolynomial ι ℂ) :
    AnalyticOnNhd ℂ (fun w => eval (g w) f) V := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionImageSup».«analyticOnNhd_eval» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_analyticOnNhd_eval_9ab2169428b1
