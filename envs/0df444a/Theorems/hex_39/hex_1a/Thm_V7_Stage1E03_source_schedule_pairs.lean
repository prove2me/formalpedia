-- Prove2me | Theorems.hex_39.hex_1a.Thm_V7_Stage1E03_source_schedule_pairs
-- name    : V7.Stage1E03.source_schedule_pairs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:22:43.69487+00:00
-- url     : https://prove2.me/theorems/391a9d33-dcff-41f4-addf-d123e0e97997
-- title:
--   Stage1 E03: source schedule pairs
-- statement:
--   The Stage1 E03 construction uses the source schedule pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L98-L115
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L98-L115

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable

theorem V7.Stage1E03.source_schedule_pairs (inst : PositiveInstance 2 d x0)
    (M : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∀ check ∈ sourceGuardSchedule inst M n,
      check.xPair ∈ sourcePlannedTrace inst M n ∧
      check.yPair ∈ sourcePlannedTrace inst M n := by sorry
