-- Prove2me | Theorems.hex_02.hex_fa.Thm_GlobalTheory_exists_finrank_quotient_span_mod_eq_one
-- name    : GlobalTheory.exists_finrank_quotient_span_mod_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:59:35.956593+00:00
-- url     : https://prove2.me/theorems/02fa5227-4548-5422-81f2-956b34b74d63
-- title:
--   Global Theory: exists finrank quotient span mod eq one
-- statement:
--   The Global Theory construction uses the exists finrank quotient span mod eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinrankQuotientSpanModEqOne.lean#L38-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinrankQuotientSpanModEqOne.lean#L38-L81

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FieldNormSurjective
import Definitions.hex_1e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TsenLangRatFunc
import Definitions.hex_c7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FiniteExtensionLang
import Definitions.hex_39.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinrankQuotientSpanModEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.exists_finrank_quotient_span_mod_eq_one :
    ∀ (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra k[X] A]
      [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] (N : ℕ), 1 ≤ N →
      ∃ f : A, f ≠ 0 ∧ Module.finrank k (A ⧸ Ideal.span {f}) % N = 1 % N := by sorry
