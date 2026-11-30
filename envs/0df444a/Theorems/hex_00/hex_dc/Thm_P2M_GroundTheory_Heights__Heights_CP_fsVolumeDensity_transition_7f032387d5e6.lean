-- Prove2me | Theorems.hex_00.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_transition_7f032387d5e6
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_transition_7f032387d5e6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:21.778476+00:00
-- url     : https://prove2.me/theorems/00dcecc5-d6f3-529b-a2fd-00bbe1b11ac0
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Volume Density transition 7f032387d5e6: P2 M Ground Theory Heights  Heights CP fs Volume Density transition 7f032387d5e6
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Volume Density transition 7f032387d5e6 construction uses the P2 M Ground Theory Heights  Heights CP fs Volume Density transition 7f032387d5e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L216-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L216-L222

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

theorem P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_transition_7f032387d5e6 (i j : Fin (N + 1)) {z : Fin N → ℂ}
    (hz : chartVec i z j ≠ 0) :
    fsVolumeDensity i z =
      |(fderiv ℝ (transition i j) z).det| * fsVolumeDensity j (transition i j z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsVolumeDensity_transition» := P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_transition_7f032387d5e6
