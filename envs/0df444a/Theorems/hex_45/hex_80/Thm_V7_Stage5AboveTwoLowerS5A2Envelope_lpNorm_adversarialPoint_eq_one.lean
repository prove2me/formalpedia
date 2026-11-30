-- Prove2me | Theorems.hex_45.hex_80.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_adversarialPoint_eq_one
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.lpNorm_adversarialPoint_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:09:54.837967+00:00
-- url     : https://prove2.me/theorems/4580a55e-1750-5b98-bcb9-cd6dab967d90
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: lp Norm adversarial Point eq one
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the lp Norm adversarial Point eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L95-L110
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L95-L110

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.lpNorm_adversarialPoint_eq_one (data : LowerCompletionData p d T)
    (hp : 0 < p) (hT : 1 ≤ T)
    (hDelta : data.Delta = (T : ℝ) ^ (-1 / p))
    (hsteps : ∀ t < T,
      (∀ s < t, data.sigma s ≠ data.sigma t) ∧
      (data.xi t = 1 ∨ data.xi t = -1)) :
    lpNorm p (adversarialPoint data) = 1 := by sorry
