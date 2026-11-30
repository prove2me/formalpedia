-- Prove2me | Theorems.hex_29.hex_f8.Thm_GlobalTheory_SpanGenLocus_notMem_support_quotient_iff
-- name    : GlobalTheory.SpanGenLocus.notMem_support_quotient_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:14:48.564802+00:00
-- url     : https://prove2.me/theorems/29f82f76-2a95-48ab-b7e6-b85bd3b62ec0
-- title:
--   Span Gen Locus: not Mem support quotient iff
-- statement:
--   The Span Gen Locus construction uses the not Mem support quotient iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportOfQuotientFlatModule.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportOfQuotientFlatModule.lean#L9-L20

import Mathlib
import Definitions.hex_ab.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportOfQuotientFlatModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open PrimeSpectrum
open GlobalTheory.SpanGenLocus

theorem GlobalTheory.SpanGenLocus.notMem_support_quotient_iff {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (q : PrimeSpectrum R) (N : Submodule R M) :
    q ∉ Module.support R (M ⧸ N) ↔ ∀ x : M, ∃ t ∉ q.asIdeal, t • x ∈ N := by sorry
