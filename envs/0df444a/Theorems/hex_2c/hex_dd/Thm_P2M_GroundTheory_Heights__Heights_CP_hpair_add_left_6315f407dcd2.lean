-- Prove2me | Theorems.hex_2c.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_add_left_6315f407dcd2
-- name    : P2M_GroundTheory_Heights__Heights_CP_hpair_add_left_6315f407dcd2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:42:05.175205+00:00
-- url     : https://prove2.me/theorems/2cdd64b8-8770-4752-94ad-c7f64ccf3a26
-- title:
--   P2 M Ground Theory Heights  Heights CP hpair add left 6315f407dcd2: P2 M Ground Theory Heights  Heights CP hpair add left 6315f407dcd2
-- statement:
--   The P2 M Ground Theory Heights  Heights CP hpair add left 6315f407dcd2 construction uses the P2 M Ground Theory Heights  Heights CP hpair add left 6315f407dcd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L18-L19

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

theorem P2M_GroundTheory_Heights__Heights_CP_hpair_add_left_6315f407dcd2 (V V' W : Fin (N + 1) → ℂ) : hpair (V + V') W = hpair V W + hpair V' W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«hpair_add_left» := P2M_GroundTheory_Heights__Heights_CP_hpair_add_left_6315f407dcd2
