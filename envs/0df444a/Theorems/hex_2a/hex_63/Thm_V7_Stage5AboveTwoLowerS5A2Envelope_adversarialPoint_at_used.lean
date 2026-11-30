-- Prove2me | Theorems.hex_2a.hex_63.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_adversarialPoint_at_used
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.adversarialPoint_at_used
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:05:44.93735+00:00
-- url     : https://prove2.me/theorems/2a638e22-ac7f-4859-8330-0462ac3f5f9d
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: adversarial Point at used
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the adversarial Point at used property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L23-L38
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L23-L38

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.adversarialPoint_at_used (data : LowerCompletionData p d T)
    (hsteps : ∀ t < T, ∀ s < t, data.sigma s ≠ data.sigma t)
    {i : ℕ} (hi : i < T) :
    adversarialPoint data (data.sigma i) = -data.Delta * data.xi i := by sorry
