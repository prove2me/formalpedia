-- Prove2me | Theorems.hex_13.hex_a8.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_final_adversarialPoint_le
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.partialH_final_adversarialPoint_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:06:31.240674+00:00
-- url     : https://prove2.me/theorems/13a81e9d-bd68-4af0-823e-159e5749fc8b
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: partial H final adversarial Point le
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the partial H final adversarial Point le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L112-L143
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/QueryGap.lean#L112-L143

import Definitions.hex_74.hex_c0.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ExactPairCompletion
import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.partialH_final_adversarialPoint_le (data : LowerCompletionData p d T)
    (hp : 0 < p) (hT : 1 ≤ T) (hdelta : 0 < data.delta)
    (hDelta : data.Delta = (T : ℝ) ^ (-1 / p))
    (hsteps : ∀ t < T,
      (∀ s < t, data.sigma s ≠ data.sigma t) ∧
      (data.xi t = 1 ∨ data.xi t = -1) ∧
      ResistingMaximumAt data t ∧
      (∀ x, data.partialH t x =
        max (data.partialG t x / 2) (lpNorm p x - 3 / 2))) :
    data.partialH (T - 1) (adversarialPoint data) ≤ -data.Delta / 2 := by sorry
