-- Prove2me | Theorems.hex_11.hex_4f.Thm_V7_Stage4AboveTwoFinalTrial_increment_of_lt
-- name    : V7.Stage4AboveTwoFinalTrial.increment_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:54.775887+00:00
-- url     : https://prove2.me/theorems/114f37a7-9dc1-4c80-b98b-00deb60c07dc
-- title:
--   Stage4 Above Two Final Trial: increment of lt
-- statement:
--   The Stage4 Above Two Final Trial construction uses the increment of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Coefficients.lean#L40-L43
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Coefficients.lean#L40-L43

import Definitions.hex_a5.hex_b2.Def_V7_Proofs_Stage4AboveTwoDualPhase_AnalyticPrefix
import Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine
import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoFinalTrial

theorem V7.Stage4AboveTwoFinalTrial.increment_of_lt {p eta : ℝ} {n k : ℕ} (hk : k < n) :
    increment p eta n k = weight p eta n k -
      (if k = 0 then 0 else weight p eta n (k - 1)) := by sorry
