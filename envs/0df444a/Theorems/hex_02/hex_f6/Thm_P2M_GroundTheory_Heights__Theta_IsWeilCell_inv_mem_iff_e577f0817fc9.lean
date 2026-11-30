-- Prove2me | Theorems.hex_02.hex_f6.Thm_P2M_GroundTheory_Heights__Theta_IsWeilCell_inv_mem_iff_e577f0817fc9
-- name    : P2M_GroundTheory_Heights__Theta_IsWeilCell_inv_mem_iff_e577f0817fc9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:35.537437+00:00
-- url     : https://prove2.me/theorems/02f697c9-5106-56c0-9d9f-dd6fa7141572
-- title:
--   P2 M Ground Theory Heights  Theta Is Weil Cell inv mem iff e577f0817fc9: P2 M Ground Theory Heights  Theta Is Weil Cell inv mem iff e577f0817fc9
-- statement:
--   The P2 M Ground Theory Heights  Theta Is Weil Cell inv mem iff e577f0817fc9 construction uses the P2 M Ground Theory Heights  Theta Is Weil Cell inv mem iff e577f0817fc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L80-L81

import Mathlib
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open scoped Pointwise
open GroundTheory.Heights₂.Theta.IsWeilCell
variable {G : Type*} [Group G] {Ω : Set G}

theorem P2M_GroundTheory_Heights__Theta_IsWeilCell_inv_mem_iff_e577f0817fc9 (hΩ : IsWeilCell Ω) {x : G} : x⁻¹ ∈ Ω ↔ x ∈ Ω := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsWeilCell».«inv_mem_iff» := P2M_GroundTheory_Heights__Theta_IsWeilCell_inv_mem_iff_e577f0817fc9
