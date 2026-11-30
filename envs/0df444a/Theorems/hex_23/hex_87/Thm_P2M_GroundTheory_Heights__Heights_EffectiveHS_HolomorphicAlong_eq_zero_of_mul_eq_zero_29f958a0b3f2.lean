-- Prove2me | Theorems.hex_23.hex_87.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_eq_zero_of_mul_eq_zero_29f958a0b3f2
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_eq_zero_of_mul_eq_zero_29f958a0b3f2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:01.154866+00:00
-- url     : https://prove2.me/theorems/23876dc0-c5ab-5db1-8026-4e1995c494a1
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along eq zero of mul eq zero 29f958a0b3f2: P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along eq zero of mul eq zero 29f958
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along eq zero of mul eq zero 29f958a0b3f2 construction uses the P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along eq zero of mul eq zero 29f958a0b3f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShareCore.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShareCore.lean#L85-L94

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_eq_zero_of_mul_eq_zero_29f958a0b3f2 [ConnectedSpace MS] {z : MS → (Fin n → ℂ)}
    {g h : MS → ℂ} (hg : HolomorphicAlong z g) (hh : HolomorphicAlong z h)
    (hgh : ∀ p, g p * h p = 0) (hg0 : g ≠ 0) : h = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«HolomorphicAlong».«eq_zero_of_mul_eq_zero» := P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_eq_zero_of_mul_eq_zero_29f958a0b3f2
