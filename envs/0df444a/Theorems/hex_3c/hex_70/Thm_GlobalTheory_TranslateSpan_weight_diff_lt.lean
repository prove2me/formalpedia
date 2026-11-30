-- Prove2me | Theorems.hex_3c.hex_70.Thm_GlobalTheory_TranslateSpan_weight_diff_lt
-- name    : GlobalTheory.TranslateSpan.weight_diff_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:47:55.316268+00:00
-- url     : https://prove2.me/theorems/3c70340f-04a8-5b91-89c0-8b86230a163c
-- title:
--   Translate Span: weight diff lt
-- statement:
--   The Translate Span construction uses the weight diff lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L31-L43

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

theorem GlobalTheory.TranslateSpan.weight_diff_lt (a r : ℂ) (p : ℂ[X]) (hp : p ≠ 0) : weight (diff a a r p) < weight p := by sorry
