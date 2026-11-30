-- Prove2me | Theorems.hex_44.hex_da.Thm_V7_Stage5AboveTwoLowerS5F_completed_partial_map_eq
-- name    : V7.Stage5AboveTwoLowerS5F.completed_partial_map_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:00:55.687674+00:00
-- url     : https://prove2.me/theorems/44dad546-6437-4c9a-8663-f7bb57643cc8
-- title:
--   Stage5 Above Two Lower S5 F: completed partial map eq
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the completed partial map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletedTrace.lean#L14-L30
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/CompletedTrace.lean#L14-L30

import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
import Definitions.hex_3b.hex_b3.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletedTrace
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLowerS5A2Envelope

theorem V7.Stage5AboveTwoLowerS5F.completed_partial_map_eq {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) (hTd : T ≤ d)
    {t : ℕ} (ht : t ≤ T) :
    (List.range t).map (fun s =>
      (unitCompletionData p d T algorithm hT hTd).completedOracle.observe
        ((unitCompletionData p d T algorithm hT hTd).queries s)) =
    (List.range t).map (fun s =>
      ((unitCompletionData p d T algorithm hT hTd).partialOracle s).observe
        ((unitCompletionData p d T algorithm hT hTd).queries s)) := by sorry
