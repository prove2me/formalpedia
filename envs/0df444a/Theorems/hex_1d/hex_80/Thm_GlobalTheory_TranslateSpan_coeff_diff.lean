-- Prove2me | Theorems.hex_1d.hex_80.Thm_GlobalTheory_TranslateSpan_coeff_diff
-- name    : GlobalTheory.TranslateSpan.coeff_diff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:58:45.907802+00:00
-- url     : https://prove2.me/theorems/1d801070-6d4f-57e2-b609-52c54bdaacf1
-- title:
--   Translate Span: coeff diff
-- statement:
--   The Translate Span construction uses the coeff diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialPolynomialCharSpan.lean#L18-L22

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

theorem GlobalTheory.TranslateSpan.coeff_diff (a b r : ℂ) (p : ℂ[X]) :
    (diff a b r p).coeff p.natDegree = (a - b) * p.leadingCoeff := by sorry
