-- Prove2me | Theorems.hex_03.hex_2f.Thm_GlobalTheory_intCast_trace_eq_trace_quotSpanNat
-- name    : GlobalTheory.intCast_trace_eq_trace_quotSpanNat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:57:45.058282+00:00
-- url     : https://prove2.me/theorems/032f3835-370a-400f-b450-b9ffe4146eb7
-- title:
--   Global Theory: int Cast trace eq trace quot Span Nat
-- statement:
--   The Global Theory construction uses the int Cast trace eq trace quot Span Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMem.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMem.lean#L64-L72

import Mathlib
import Definitions.hex_82.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.intCast_trace_eq_trace_quotSpanNat {S : Type} [CommRing S] [Module.Free ℤ S] [Module.Finite ℤ S]
    (n : ℕ) [NeZero n] [Algebra (ZMod n) (S ⧸ Ideal.span {((n : ℕ) : S)})] (x : S) :
    ((Algebra.trace ℤ S x : ℤ) : ZMod n) =
      Algebra.trace (ZMod n) (S ⧸ Ideal.span {((n : ℕ) : S)}) (Ideal.Quotient.mk _ x) := by sorry
