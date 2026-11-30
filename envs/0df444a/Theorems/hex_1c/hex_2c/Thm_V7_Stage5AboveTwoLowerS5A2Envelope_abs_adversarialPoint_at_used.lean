-- Prove2me | Theorems.hex_1c.hex_2c.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_abs_adversarialPoint_at_used
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.abs_adversarialPoint_at_used
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:10:37.836966+00:00
-- url     : https://prove2.me/theorems/1c2ca593-20e3-4191-98e2-8be5b673bacb
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: abs adversarial Point at used
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the abs adversarial Point at used property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L53-L62
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L53-L62

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.abs_adversarialPoint_at_used (data : LowerCompletionData p d T)
    (hDelta : 0 ≤ data.Delta)
    (hsteps : ∀ t < T,
      (∀ s < t, data.sigma s ≠ data.sigma t) ∧
      (data.xi t = 1 ∨ data.xi t = -1))
    {i : ℕ} (hi : i < T) :
    |adversarialPoint data (data.sigma i)| = data.Delta := by sorry
