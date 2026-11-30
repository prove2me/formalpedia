-- Prove2me | Theorems.hex_2a.hex_5f.Thm_V7_Stage6StrictDeterministic_hardValue_of_middle
-- name    : V7.Stage6StrictDeterministic.hardValue_of_middle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:17:10.319563+00:00
-- url     : https://prove2.me/theorems/2a5f3763-81c6-45eb-b21c-2fb0d36b40dc
-- title:
--   Stage6 Strict Deterministic: hard Value of middle
-- statement:
--   The Stage6 Strict Deterministic construction uses the hard Value of middle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L19-L22
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L19-L22

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardValue_of_middle {eps H z : ℝ} (hzH : H < z) (hz3 : z ≤ 3 * H) :
    hardValue eps H z =
      -(2 * eps) * z + ((2 * eps) / (2 * H)) * (z - H) ^ 2 := by sorry
