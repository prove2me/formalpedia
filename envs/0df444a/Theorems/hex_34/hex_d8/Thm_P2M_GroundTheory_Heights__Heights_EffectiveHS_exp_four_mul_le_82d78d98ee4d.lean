-- Prove2me | Theorems.hex_34.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_four_mul_le_82d78d98ee4d
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_four_mul_le_82d78d98ee4d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:53:26.429221+00:00
-- url     : https://prove2.me/theorems/34d86c4d-8e17-4646-87ed-8a3a86376bf4
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS exp four mul le 82d78d98ee4d: P2 M Ground Theory Heights  Heights Effective HS exp four mul le 82d78d98ee4d
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS exp four mul le 82d78d98ee4d construction uses the P2 M Ground Theory Heights  Heights Effective HS exp four mul le 82d78d98ee4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShare.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/PShare.lean#L33-L37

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

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_four_mul_le_82d78d98ee4d {rh K : ℝ} {a e : ℕ} (hK : -K ≤ rh) (hae : e ≤ 16 * a) :
    Real.exp (-(4 * rh)) ^ a ≤ Real.exp (K * (4 * a - e / 4)) * Real.exp (-(rh / 4)) ^ e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«exp_four_mul_le» := P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_four_mul_le_82d78d98ee4d
