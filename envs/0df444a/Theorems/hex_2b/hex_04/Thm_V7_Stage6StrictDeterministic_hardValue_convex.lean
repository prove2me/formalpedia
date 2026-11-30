-- Prove2me | Theorems.hex_2b.hex_04.Thm_V7_Stage6StrictDeterministic_hardValue_convex
-- name    : V7.Stage6StrictDeterministic.hardValue_convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:32:08.537519+00:00
-- url     : https://prove2.me/theorems/2b0403c2-a4a7-482c-b6bb-22c8d348da12
-- title:
--   Stage6 Strict Deterministic: hard Value convex
-- statement:
--   Scalar convexity follows from the globally monotone literal derivative.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L260-L266
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/ScalarHard.lean#L260-L266

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.hardValue_convex {eps H : ℝ} (heps : 0 < eps) (hH : 0 < H) :
    ConvexOn ℝ Set.univ (hardValue eps H) := by sorry
