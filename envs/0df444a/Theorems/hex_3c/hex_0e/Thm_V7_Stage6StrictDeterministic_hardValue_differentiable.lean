-- Prove2me | Theorems.hex_3c.hex_0e.Thm_V7_Stage6StrictDeterministic_hardValue_differentiable
-- name    : V7.Stage6StrictDeterministic.hardValue_differentiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:31:36.466292+00:00
-- url     : https://prove2.me/theorems/3c0e0811-bc18-5c74-99b9-33adca3b7678
-- title:
--   Stage6 Strict Deterministic: hard Value differentiable
-- statement:
--   The Stage6 Strict Deterministic construction uses the hard Value differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L202-L204
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L202-L204

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardValue_differentiable {eps H : ℝ} (hH : 0 < H) :
    Differentiable ℝ (hardValue eps H) := by sorry
