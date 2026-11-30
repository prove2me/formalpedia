-- Prove2me | Theorems.hex_30.hex_ae.Thm_ThreeSum_TernaryCarryCode_codeOfCarry_initial
-- name    : ThreeSum.TernaryCarryCode.codeOfCarry_initial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:22:35.103742+00:00
-- url     : https://prove2.me/theorems/30ae7bdc-74dd-42b7-a6b5-182e9c3d9be1
-- title:
--   Ternary Carry Code: code Of Carry initial
-- statement:
--   The Ternary Carry Code construction uses the code Of Carry initial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryCarryCode.lean#L69-L79
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryCarryCode.lean#L69-L79

import Definitions.hex_ae.hex_ec.Def_Submission_ThreeSum_TernarySignedReduction
import Definitions.hex_94.hex_27.Def_Submission_ThreeSum_TernarySignedModes
import Mathlib.Data.Nat.Digits.Lemmas
import Definitions.hex_a0.hex_04.Def_Submission_ThreeSumApsp_Util_List
import Definitions.hex_cd.hex_a3.Def_Submission_ThreeSum_TernaryCarryCode
set_option autoImplicit false
open ThreeSum ThreeSum.TernaryCarryCode
open TernarySignedDigits TernarySignedReduction Finset

theorem ThreeSum.TernaryCarryCode.codeOfCarry_initial {J : ℕ} {c : CarryWord J} (hc : ValidCarry c) :
    digit 2 (codeOfCarry c) 0=0 := by sorry
