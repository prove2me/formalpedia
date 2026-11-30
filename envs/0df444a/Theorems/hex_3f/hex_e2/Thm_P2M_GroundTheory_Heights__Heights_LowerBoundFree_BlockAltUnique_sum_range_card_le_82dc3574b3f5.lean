-- Prove2me | Theorems.hex_3f.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_sum_range_card_le_82dc3574b3f5
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_sum_range_card_le_82dc3574b3f5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:02:11.759819+00:00
-- url     : https://prove2.me/theorems/3fe27381-95b0-56c6-8591-70696e18083e
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique sum range card le 82dc3574b3f5: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique sum range card le 82dc3574b3
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique sum range card le 82dc3574b3f5 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique sum range card le 82dc3574b3f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L13-L29

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_sum_range_card_le_82dc3574b3f5 (S : Finset ℕ) :
    ∑ x ∈ Finset.range S.card, x ≤ ∑ x ∈ S, x ∧
      ((∃ x ∈ S, S.card ≤ x) → ∑ x ∈ Finset.range S.card, x < ∑ x ∈ S, x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«sum_range_card_le» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_sum_range_card_le_82dc3574b3f5
