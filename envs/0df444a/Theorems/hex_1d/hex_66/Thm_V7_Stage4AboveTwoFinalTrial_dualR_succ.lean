-- Prove2me | Theorems.hex_1d.hex_66.Thm_V7_Stage4AboveTwoFinalTrial_dualR_succ
-- name    : V7.Stage4AboveTwoFinalTrial.dualR_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:06:50.495892+00:00
-- url     : https://prove2.me/theorems/1d667f2a-891b-5d59-99e8-f8e508de62bf
-- title:
--   Stage4 Above Two Final Trial: dual R succ
-- statement:
--   The Stage4 Above Two Final Trial construction uses the dual R succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Trajectory.lean#L159-L174
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Trajectory.lean#L159-L174

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
import Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
import Theorems.hex_5b.hex_67.Thm_V7_Stage3BelowTwoS3F_dualR_succ

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial

theorem V7.Stage4AboveTwoFinalTrial.dualR_succ (p eta : ℝ) (n k : ℕ) (oracle : PairOracle d) :
    dualR p eta n oracle (k + 1) = dualR p eta n oracle k -
      weightedSum (k + 2) (fun i => coeffB p eta n (n - i) (n - 1 - k))
        (fun i => oracle.gradient (dualQ p eta n oracle i)) := by sorry
