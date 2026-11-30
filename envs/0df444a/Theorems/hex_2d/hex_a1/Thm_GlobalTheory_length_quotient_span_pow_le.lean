-- Prove2me | Theorems.hex_2d.hex_a1.Thm_GlobalTheory_length_quotient_span_pow_le
-- name    : GlobalTheory.length_quotient_span_pow_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:43.98661+00:00
-- url     : https://prove2.me/theorems/2da14222-b4c7-4ac7-8c05-e12e0b9cefec
-- title:
--   Global Theory: length quotient span pow le
-- statement:
--   The Global Theory construction uses the length quotient span pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSpanPowLeMulLength.lean#L6-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSpanPowLeMulLength.lean#L6-L45

import Mathlib
import Definitions.hex_6f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSpanPowLeMulLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
open GlobalTheory

theorem GlobalTheory.length_quotient_span_pow_le (O : Type) [CommRing O] (p : O) (n : ℕ) :
    Module.length O (O ⧸ Ideal.span {p ^ n}) ≤ (n : ℕ∞) * Module.length O (O ⧸ Ideal.span {p}) := by sorry
