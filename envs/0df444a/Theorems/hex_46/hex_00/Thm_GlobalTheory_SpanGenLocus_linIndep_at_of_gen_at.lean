-- Prove2me | Theorems.hex_46.hex_00.Thm_GlobalTheory_SpanGenLocus_linIndep_at_of_gen_at
-- name    : GlobalTheory.SpanGenLocus.linIndep_at_of_gen_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:54.258325+00:00
-- url     : https://prove2.me/theorems/46002a9f-055f-41ec-8a4b-6f5477d1727f
-- title:
--   Span Gen Locus: lin Indep at of gen at
-- statement:
--   The Span Gen Locus construction uses the lin Indep at of gen at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportOfQuotientFlatModule.lean#L22-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportOfQuotientFlatModule.lean#L22-L71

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

theorem GlobalTheory.SpanGenLocus.linIndep_at_of_gen_at {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] (q : PrimeSpectrum R) {r : ℕ}
    (hr : Module.rankAtStalk M q = r) (n : Fin r → M)
    (hgen : ∀ x : M, ∃ t ∉ q.asIdeal, t • x ∈ Submodule.span R (Set.range n))
    (c : Fin r → R) (hc : ∑ i, c i • n i = 0) : ∃ t ∉ q.asIdeal, ∀ i, t * c i = 0 := by sorry
