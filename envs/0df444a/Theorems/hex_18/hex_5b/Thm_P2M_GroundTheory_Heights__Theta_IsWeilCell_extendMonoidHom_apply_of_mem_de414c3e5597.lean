-- Prove2me | Theorems.hex_18.hex_5b.Thm_P2M_GroundTheory_Heights__Theta_IsWeilCell_extendMonoidHom_apply_of_mem_de414c3e5597
-- name    : P2M_GroundTheory_Heights__Theta_IsWeilCell_extendMonoidHom_apply_of_mem_de414c3e5597
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:36:52.864409+00:00
-- url     : https://prove2.me/theorems/185b4115-0525-4107-9a66-aa1035ecc7da
-- title:
--   P2 M Ground Theory Heights  Theta Is Weil Cell extend Monoid Hom apply of mem de414c3e5597: P2 M Ground Theory Heights  Theta Is Weil Cell extend Monoid Hom apply of mem de414c3e5597
-- statement:
--   The P2 M Ground Theory Heights  Theta Is Weil Cell extend Monoid Hom apply of mem de414c3e5597 construction uses the P2 M Ground Theory Heights  Theta Is Weil Cell extend Monoid Hom apply of mem de414c3e5597 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L209-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/Weil/Birational.lean#L209-L212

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
variable {N : Type*} [Monoid N] {S : G → N}

theorem P2M_GroundTheory_Heights__Theta_IsWeilCell_extendMonoidHom_apply_of_mem_de414c3e5597 (hΩ : IsWeilCell Ω) (hS : IsMulOn Ω S) {x₀ : G}
    (hx₀ : x₀ ∈ Ω) (hu : IsUnit (S x₀)) {x : G} (hx : x ∈ Ω) :
    hΩ.extendMonoidHom hS hx₀ hu x = S x := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsWeilCell».«extendMonoidHom_apply_of_mem» := P2M_GroundTheory_Heights__Theta_IsWeilCell_extendMonoidHom_apply_of_mem_de414c3e5597
