-- Prove2me | Theorems.hex_04.hex_cd.Thm_GlobalTheory_isCompact_compl_support_quotient_span
-- name    : GlobalTheory.isCompact_compl_support_quotient_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:27:58.834616+00:00
-- url     : https://prove2.me/theorems/04cd0604-b844-5dc8-a521-c6f2df912181
-- title:
--   Global Theory: is Compact compl support quotient span
-- statement:
--   The Global Theory construction uses the is Compact compl support quotient span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportOfQuotientFlatModule.lean#L196-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupportOfQuotientFlatModule.lean#L196-L219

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
open SpanGenLocus

theorem GlobalTheory.isCompact_compl_support_quotient_span :
    ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
      [Module.Flat R M] (r : ℕ), (∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r) →
      ∀ s : Fin r → M, IsCompact (Module.support R (M ⧸ Submodule.span R (Set.range s)))ᶜ := by sorry
