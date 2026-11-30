-- Prove2me | Theorems.hex_31.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_mul_839ff0f5ebd3
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_mul_839ff0f5ebd3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:41:01.336637+00:00
-- url     : https://prove2.me/theorems/318d3cb9-0a32-5948-a18c-288fd732fe4c
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along mul 839ff0f5ebd3: P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along mul 839ff0f5ebd3
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along mul 839ff0f5ebd3 construction uses the P2 M Ground Theory Heights  Heights Effective HS Holomorphic Along mul 839ff0f5ebd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShareCore.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShareCore.lean#L42-L47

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_mul_839ff0f5ebd3 {z : MS → (Fin n → ℂ)} {u v : MS → ℂ}
    (hu : HolomorphicAlong z u) (hv : HolomorphicAlong z v) :
    HolomorphicAlong z (fun p => u p * v p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«HolomorphicAlong».«mul» := P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_mul_839ff0f5ebd3
