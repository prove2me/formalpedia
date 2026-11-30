-- Prove2me | Theorems.hex_19.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_eq_zero_of_eventually_46611d218b16
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_eq_zero_of_eventually_46611d218b16
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:13.23313+00:00
-- url     : https://prove2.me/theorems/19c4cd46-01f8-4421-ad41-9f0cc814c483
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along eq zero of eventually 46611d218b16: P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along eq zero of eventually 46611d21
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along eq zero of eventually 46611d218b16 construction uses the P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along eq zero of eventually 46611d218b16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShareCore.lean#L55-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShareCore.lean#L55-L83

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore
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
open Filter Topology
noncomputable section
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_eq_zero_of_eventually_46611d218b16 [ConnectedSpace MS] {z : MS → (Fin n → ℂ)}
    {u : MS → ℂ} (hu : HolomorphicAlong z u) {p₀ : MS} (h₀ : u =ᶠ[𝓝 p₀] 0) : u = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«HolomorphicAlong».«eq_zero_of_eventually» := P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_eq_zero_of_eventually_46611d218b16
