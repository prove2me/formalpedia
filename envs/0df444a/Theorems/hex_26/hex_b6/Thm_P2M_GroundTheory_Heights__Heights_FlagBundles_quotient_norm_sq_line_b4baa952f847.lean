-- Prove2me | Theorems.hex_26.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_norm_sq_line_b4baa952f847
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_norm_sq_line_b4baa952f847
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:42:21.847896+00:00
-- url     : https://prove2.me/theorems/26b6b354-9b46-43fc-8ca1-3e8ec10c631e
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles quotient norm sq line b4baa952f847: P2 M Ground Theory Heights  Heights Flag Bundles quotient norm sq line b4baa952f847
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles quotient norm sq line b4baa952f847 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles quotient norm sq line b4baa952f847 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSectionNormLog.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSectionNormLog.lean#L20-L27

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_1f.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSectionNormLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped InnerProductSpace ComplexConjugate
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_norm_sq_line_b4baa952f847 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e₁ e₂ : E) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) :
    ‖(Submodule.Quotient.mk e₁ : E ⧸ ℂ ∙ e₂)‖ ^ 2 = 1 - ‖⟪e₁, e₂⟫_ℂ‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«quotient_norm_sq_line» := P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_norm_sq_line_b4baa952f847
