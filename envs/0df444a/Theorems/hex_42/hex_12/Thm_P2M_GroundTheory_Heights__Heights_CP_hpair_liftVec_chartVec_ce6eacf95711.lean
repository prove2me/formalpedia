-- Prove2me | Theorems.hex_42.hex_12.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_liftVec_chartVec_ce6eacf95711
-- name    : P2M_GroundTheory_Heights__Heights_CP_hpair_liftVec_chartVec_ce6eacf95711
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:40:59.578537+00:00
-- url     : https://prove2.me/theorems/42121373-7b64-4dd3-ae79-5ba1d0906322
-- title:
--   P2 M Ground Theory Heights  Heights CP hpair lift Vec chart Vec ce6eacf95711: P2 M Ground Theory Heights  Heights CP hpair lift Vec chart Vec ce6eacf95711
-- statement:
--   The P2 M Ground Theory Heights  Heights CP hpair lift Vec chart Vec ce6eacf95711 construction uses the P2 M Ground Theory Heights  Heights CP hpair lift Vec chart Vec ce6eacf95711 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L66-L68

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_hpair_liftVec_chartVec_ce6eacf95711 (i : Fin (N + 1)) (ξ z : Fin N → ℂ) :
    hpair (liftVec i ξ) (chartVec i z) = ∑ k, ξ k * conj (z k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«hpair_liftVec_chartVec» := P2M_GroundTheory_Heights__Heights_CP_hpair_liftVec_chartVec_ce6eacf95711
