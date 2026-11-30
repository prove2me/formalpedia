-- Prove2me | Theorems.hex_33.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_sum_le_of_injOn_de8616fdecd8
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_sum_le_of_injOn_de8616fdecd8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:02:45.021398+00:00
-- url     : https://prove2.me/theorems/33ec91b5-68ad-5204-a428-afbdd613cb41
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique sum le of inj On de8616fdecd8: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique sum le of inj On de8616fdecd8
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique sum le of inj On de8616fdecd8 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique sum le of inj On de8616fdecd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L31-L47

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_sum_le_of_injOn_de8616fdecd8 {ι : Type*} (B : Finset ι) (f g : ι → ℕ) (hf : Set.InjOn f B)
    (hg : Set.InjOn g B) (hgB : ∀ i ∈ B, g i < B.card) :
    ∑ i ∈ B, g i ≤ ∑ i ∈ B, f i ∧ ((∃ i ∈ B, B.card ≤ f i) → ∑ i ∈ B, g i < ∑ i ∈ B, f i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«sum_le_of_injOn» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_sum_le_of_injOn_de8616fdecd8
