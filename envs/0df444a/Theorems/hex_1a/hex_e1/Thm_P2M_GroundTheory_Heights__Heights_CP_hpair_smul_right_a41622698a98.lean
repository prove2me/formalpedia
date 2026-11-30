-- Prove2me | Theorems.hex_1a.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_CP_hpair_smul_right_a41622698a98
-- name    : P2M_GroundTheory_Heights__Heights_CP_hpair_smul_right_a41622698a98
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:45:36.433311+00:00
-- url     : https://prove2.me/theorems/1ae12d49-51e4-4109-9860-86931bc0bc4c
-- title:
--   P2 M Ground Theory Heights  Heights CP hpair smul right a41622698a98: P2 M Ground Theory Heights  Heights CP hpair smul right a41622698a98
-- statement:
--   The P2 M Ground Theory Heights  Heights CP hpair smul right a41622698a98 construction uses the P2 M Ground Theory Heights  Heights CP hpair smul right a41622698a98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L30-L35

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

theorem P2M_GroundTheory_Heights__Heights_CP_hpair_smul_right_a41622698a98 (c : ℂ) (V W : Fin (N + 1) → ℂ) :
    hpair V (c • W) = conj c * hpair V W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«hpair_smul_right» := P2M_GroundTheory_Heights__Heights_CP_hpair_smul_right_a41622698a98
