-- Prove2me | Theorems.hex_08.hex_14.Thm_V7_Stage6StrictDeterministic_hardValue_of_le
-- name    : V7.Stage6StrictDeterministic.hardValue_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:19:27.003805+00:00
-- url     : https://prove2.me/theorems/081440dd-efed-5e0c-8c6c-5daaf49ccd54
-- title:
--   Stage6 Strict Deterministic: hard Value of le
-- statement:
--   The Stage6 Strict Deterministic construction uses the hard Value of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L16-L17
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L16-L17

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardValue_of_le {eps H z : ℝ} (hz : z ≤ H) :
    hardValue eps H z = -(2 * eps) * z := by sorry
