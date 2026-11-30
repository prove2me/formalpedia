-- Prove2me | Theorems.hex_1a.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_quarter_le_2b97ce35c5df
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_quarter_le_2b97ce35c5df
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:53:30.774953+00:00
-- url     : https://prove2.me/theorems/1a9c4167-f9e5-594f-874d-9a9dc59534b5
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS exp quarter le 2b97ce35c5df: P2 M Ground Theory Heights  Heights Effective HS exp quarter le 2b97ce35c5df
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS exp quarter le 2b97ce35c5df construction uses the P2 M Ground Theory Heights  Heights Effective HS exp quarter le 2b97ce35c5df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShare.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShare.lean#L23-L31

import Mathlib
import Definitions.hex_a4.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShareBound
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore
import Definitions.hex_d4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShare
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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_quarter_le_2b97ce35c5df {rh wn cw : ℝ} (hcw : 0 < cw) (hwn : 0 ≤ wn)
    (h : cw * Real.exp (-(rh / 2)) ≤ wn ^ 2) : Real.exp (-(rh / 4)) ≤ wn / Real.sqrt cw := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«exp_quarter_le» := P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_quarter_le_2b97ce35c5df
