-- Prove2me | Theorems.hex_16.hex_ea.Thm_GlobalTheory_log_div_sub_one_le_of_lt
-- name    : GlobalTheory.log_div_sub_one_le_of_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:11.266573+00:00
-- url     : https://prove2.me/theorems/16ea38a8-c486-54b1-8220-45a4472e3e39
-- title:
--   Global Theory: log div sub one le of lt
-- statement:
--   The Global Theory construction uses the log div sub one le of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSubOneLeThreeMulLogAddOne.lean#L76-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSubOneLeThreeMulLogAddOne.lean#L76-L88

import Mathlib
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.log_div_sub_one_le_of_lt {B p : ℕ} (hB : 1 ≤ B) (h : B < p) :
    Real.log p / ((p : ℝ) - 1) ≤ (Real.log B + 1) / B := by sorry
