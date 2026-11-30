-- Prove2me | Theorems.hex_38.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_norm_det_le_of_loewner_f1c65a416980
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_norm_det_le_of_loewner_f1c65a416980
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:22:18.373994+00:00
-- url     : https://prove2.me/theorems/38d637ed-d1b8-4e4d-ad8d-46214ce06b41
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free norm det le of loewner f1c65a416980: P2 M Ground Theory Heights  Heights Lower Bound Free norm det le of loewner f1c65a416980
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free norm det le of loewner f1c65a416980 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free norm det le of loewner f1c65a416980 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LoewnerDetBound.lean#L33-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LoewnerDetBound.lean#L33-L112

import Mathlib
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open Matrix
open scoped MatrixOrder ComplexOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_norm_det_le_of_loewner_f1c65a416980 {H A : Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (h₁ : ((c : ℂ) • A - H).PosSemidef) (h₂ : ((c : ℂ) • A + H).PosSemidef) :
    0 ≤ A.det.re ∧ A.det.im = 0 ∧ ‖H.det‖ ≤ c ^ Fintype.card n * A.det.re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«norm_det_le_of_loewner» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_norm_det_le_of_loewner_f1c65a416980
