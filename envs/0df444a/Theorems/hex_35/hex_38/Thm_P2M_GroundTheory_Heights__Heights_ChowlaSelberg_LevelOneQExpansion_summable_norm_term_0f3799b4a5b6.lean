-- Prove2me | Theorems.hex_35.hex_38.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_summable_norm_term_0f3799b4a5b6
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_summable_norm_term_0f3799b4a5b6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:52.071168+00:00
-- url     : https://prove2.me/theorems/35384e45-aeca-5b9a-a9d8-39c945353020
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion summable norm term 0f3799b4a5b6: P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion summable norm term 0f37
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion summable norm term 0f3799b4a5b6 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion summable norm term 0f3799b4a5b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PLevelOneQExpansion.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PLevelOneQExpansion.lean#L50-L55

import Mathlib
import Definitions.hex_fd.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LevelOneQExpansion
import Definitions.hex_20.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_JQExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
open scoped Real MatrixGroups Manifold
local notation "𝕢" => Function.Periodic.qParam
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.LevelOneQExpansion

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_summable_norm_term_0f3799b4a5b6 {a : PowerSeries ℤ} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ (z : ℂ) (n : ℕ), ‖term a z n‖ ≤ M * (‖z‖ / r) ^ n) {z : ℂ} (hz : ‖z‖ < r) :
    Summable fun n ↦ ‖term a z n‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«LevelOneQExpansion».«summable_norm_term» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_summable_norm_term_0f3799b4a5b6
