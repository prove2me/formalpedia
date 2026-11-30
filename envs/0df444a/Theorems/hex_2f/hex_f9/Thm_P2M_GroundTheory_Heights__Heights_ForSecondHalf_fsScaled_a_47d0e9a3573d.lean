-- Prove2me | Theorems.hex_2f.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_a_47d0e9a3573d
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_a_47d0e9a3573d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:20:19.313274+00:00
-- url     : https://prove2.me/theorems/2ff9f5d0-4c8e-59c6-8714-3f811d2131f0
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half fs Scaled a 47d0e9a3573d: P2 M Ground Theory Heights  Heights For Second Half fs Scaled a 47d0e9a3573d
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half fs Scaled a 47d0e9a3573d construction uses the P2 M Ground Theory Heights  Heights For Second Half fs Scaled a 47d0e9a3573d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FSScaled.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FSScaled.lean#L16-L18

import Mathlib
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
variable {K : Type} [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_a_47d0e9a3573d (ι : K → Type) [∀ k, Fintype (ι k)] (C : ℝ) : (fsScaled ι C).a = fun _ => 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«fsScaled_a» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_a_47d0e9a3573d
