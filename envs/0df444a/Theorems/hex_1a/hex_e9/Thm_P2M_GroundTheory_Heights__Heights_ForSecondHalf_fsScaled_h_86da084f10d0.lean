-- Prove2me | Theorems.hex_1a.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_h_86da084f10d0
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_h_86da084f10d0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:20:25.845779+00:00
-- url     : https://prove2.me/theorems/1ae9564b-a68e-5a19-87d1-04151cd0e850
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half fs Scaled h 86da084f10d0: P2 M Ground Theory Heights  Heights For Second Half fs Scaled h 86da084f10d0
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half fs Scaled h 86da084f10d0 construction uses the P2 M Ground Theory Heights  Heights For Second Half fs Scaled h 86da084f10d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FSScaled.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/FSScaled.lean#L20-L22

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

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_h_86da084f10d0 (ι : K → Type) [∀ k, Fintype (ι k)] {C : ℝ} (hC : 0 < C) (z : (Σ k, ι k) → ℂ) :
    (fsScaled ι C).h z = C * (fsH ι).h z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«fsScaled_h» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_h_86da084f10d0
