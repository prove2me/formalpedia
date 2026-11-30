-- Prove2me | Theorems.hex_03.hex_53.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_local_quot_27f3fa131643
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_local_quot_27f3fa131643
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:54:25.505315+00:00
-- url     : https://prove2.me/theorems/035361ac-3d26-597f-a87e-e7edff07ce18
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot local quot 27f3fa131643: P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot local quot 27f3fa131643
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot local quot 27f3fa131643 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Dim One Quot local quot 27f3fa131643 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L13-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOneQuot.lean#L13-L30

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_local_quot_27f3fa131643 {f σ : ℂ → ℂ} {z₀ : ℂ} {m : ℕ} (hf : AnalyticAt ℂ f z₀)
    (hσ : AnalyticAt ℂ σ z₀) (hσ0 : σ z₀ = 0) (hσ' : deriv σ z₀ ≠ 0)
    (hfm : ∀ k < m, iteratedDeriv k f z₀ = 0) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q z₀ ∧ (∀ᶠ z in 𝓝 z₀, f z = σ z ^ m * Q z) ∧
      ∀ᶠ z in 𝓝[≠] z₀, σ z ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionDimOneQuot».«local_quot» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_local_quot_27f3fa131643
