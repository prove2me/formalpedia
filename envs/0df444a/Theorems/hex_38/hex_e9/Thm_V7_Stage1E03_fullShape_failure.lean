-- Prove2me | Theorems.hex_38.hex_e9.Thm_V7_Stage1E03_fullShape_failure
-- name    : V7.Stage1E03.fullShape_failure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:41:14.624961+00:00
-- url     : https://prove2.me/theorems/38e914fa-e553-5343-a221-9c5fb4babf16
-- title:
--   Stage1 E03: full Shape failure
-- statement:
--   The Stage1 E03 construction uses the full Shape failure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L378-L403
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L378-L403

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable

theorem V7.Stage1E03.fullShape_failure {inst : PositiveInstance 2 d x0}
    {eps M : ℝ} {n : ℕ} {report : TrialReport d}
    (hshape : FullReportShape inst eps M n report)
    {failed : ObservableGuardCheck d} (hout : report.outcome = .scale failed) :
    FailureLedger 2 M report failed := by sorry
