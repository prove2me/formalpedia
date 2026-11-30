-- Prove2me | Theorems.hex_1f.hex_fc.Thm_GlobalTheory_TranslateSpan_diff_self_ne_zero
-- name    : GlobalTheory.TranslateSpan.diff_self_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:48:14.934592+00:00
-- url     : https://prove2.me/theorems/1ffcbc7e-e15b-4b9a-baf3-3faab6c9ab3e
-- title:
--   Translate Span: diff self ne zero
-- statement:
--   The Translate Span construction uses the diff self ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L51-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L51-L73

import Mathlib
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.TranslateSpan

theorem GlobalTheory.TranslateSpan.diff_self_ne_zero (a r : ℂ) (p : ℂ[X]) (ha : a ≠ 0) (hr : r ≠ 0) (hp : p.natDegree ≠ 0) :
    diff a a r p ≠ 0 := by sorry
