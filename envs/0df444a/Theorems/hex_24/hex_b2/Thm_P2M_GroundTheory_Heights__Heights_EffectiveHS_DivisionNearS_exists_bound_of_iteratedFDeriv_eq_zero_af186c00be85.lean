-- Prove2me | Theorems.hex_24.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exists_bound_of_iteratedFDeriv_eq_zero_af186c00be85
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exists_bound_of_iteratedFDeriv_eq_zero_af186c00be85
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:08.990337+00:00
-- url     : https://prove2.me/theorems/24b28552-3908-4188-9bb2-b990d29101d8
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Division Near S exists bound of iterated FDeriv eq zero af186c00be85: P2 M Ground Theory Heights  Heights Effective HS Division Near S exists bound of
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Division Near S exists bound of iterated FDeriv eq zero af186c00be85 construction uses the P2 M Ground Theory Heights  Heights Effective HS Division Near S exists bound of iterated FDeriv eq zero af186c00be85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSLocal.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionNearSLocal.lean#L13-L31

import Mathlib
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal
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
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exists_bound_of_iteratedFDeriv_eq_zero_af186c00be85 {D : ℕ} {f : (Fin D → ℂ) → ℂ}
    {w₀ : Fin D → ℂ} (hf : AnalyticAt ℂ f w₀) (m : ℕ)
    (h0 : ∀ k < m, iteratedFDeriv ℂ k f w₀ = 0) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 w₀, ‖f w‖ ≤ C * ‖w - w₀‖ ^ m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«DivisionNearS».«exists_bound_of_iteratedFDeriv_eq_zero» := P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_exists_bound_of_iteratedFDeriv_eq_zero_af186c00be85
