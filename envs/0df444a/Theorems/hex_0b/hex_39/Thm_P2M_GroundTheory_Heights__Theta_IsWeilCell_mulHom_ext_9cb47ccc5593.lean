-- Prove2me | Theorems.hex_0b.hex_39.Thm_P2M_GroundTheory_Heights__Theta_IsWeilCell_mulHom_ext_9cb47ccc5593
-- name    : P2M_GroundTheory_Heights__Theta_IsWeilCell_mulHom_ext_9cb47ccc5593
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:27.522839+00:00
-- url     : https://prove2.me/theorems/0b39b634-0a86-4169-b7a2-74a60201bcfd
-- title:
--   P2 M Ground Theory Heights  Theta Is Weil Cell mul Hom ext 9cb47ccc5593: P2 M Ground Theory Heights  Theta Is Weil Cell mul Hom ext 9cb47ccc5593
-- statement:
--   The P2 M Ground Theory Heights  Theta Is Weil Cell mul Hom ext 9cb47ccc5593 construction uses the P2 M Ground Theory Heights  Theta Is Weil Cell mul Hom ext 9cb47ccc5593 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L188-L191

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
variable {M : Type*} [Semigroup M] {R : G → M}

theorem P2M_GroundTheory_Heights__Theta_IsWeilCell_mulHom_ext_9cb47ccc5593 (hΩ : IsWeilCell Ω) {Φ Ψ : G →ₙ* M} (h : ∀ x ∈ Ω, Φ x = Ψ x) : Φ = Ψ := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsWeilCell».«mulHom_ext» := P2M_GroundTheory_Heights__Theta_IsWeilCell_mulHom_ext_9cb47ccc5593
