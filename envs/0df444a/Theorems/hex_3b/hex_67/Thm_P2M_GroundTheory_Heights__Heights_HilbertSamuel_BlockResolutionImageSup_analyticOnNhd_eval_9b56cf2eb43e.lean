-- Prove2me | Theorems.hex_3b.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_analyticOnNhd_eval_9b56cf2eb43e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_analyticOnNhd_eval_9b56cf2eb43e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:17:32.916855+00:00
-- url     : https://prove2.me/theorems/3b67d5c1-f582-5eba-a0f3-522c0fca1919
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup analytic On Nhd eval 9b56cf2eb43e: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup analytic
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup analytic On Nhd eval 9b56cf2eb43e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup analytic On Nhd eval 9b56cf2eb43e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionImageSup.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionImageSup.lean#L14-L20

import Mathlib
import Definitions.hex_bd.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_1c.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionImageSup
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionImageSup

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_analyticOnNhd_eval_9b56cf2eb43e {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type*} {V : Set E}
    {g : E → σ → ℂ} (hg : ∀ i, AnalyticOnNhd ℂ (fun w => g w i) V) (f : MvPolynomial σ ℂ) :
    AnalyticOnNhd ℂ (fun w => eval (g w) f) V := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockResolutionImageSup».«analyticOnNhd_eval» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_analyticOnNhd_eval_9b56cf2eb43e
