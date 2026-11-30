-- Prove2me | Theorems.hex_1e.hex_91.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_chartVec_self_2e7dd95d11d2
-- name    : P2M_GroundTheory_Heights__Heights_CP_hpair_chartVec_self_2e7dd95d11d2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:49:25.194746+00:00
-- url     : https://prove2.me/theorems/1e9173e5-2e21-5ab8-882c-29655a9ad382
-- title:
--   P2 M Ground Theory Heights  Heights CP hpair chart Vec self 2e7dd95d11d2: P2 M Ground Theory Heights  Heights CP hpair chart Vec self 2e7dd95d11d2
-- statement:
--   The P2 M Ground Theory Heights  Heights CP hpair chart Vec self 2e7dd95d11d2 construction uses the P2 M Ground Theory Heights  Heights CP hpair chart Vec self 2e7dd95d11d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L74-L77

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

theorem P2M_GroundTheory_Heights__Heights_CP_hpair_chartVec_self_2e7dd95d11d2 (i : Fin (N + 1)) (z : Fin N → ℂ) :
    hpair (chartVec i z) (chartVec i z) = 1 + (normSqSum z : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«hpair_chartVec_self» := P2M_GroundTheory_Heights__Heights_CP_hpair_chartVec_self_2e7dd95d11d2
