-- Prove2me | Theorems.hex_40.hex_96.Thm_GlobalTheory_isLocalization_fractionRing_of_finite_polynomial
-- name    : GlobalTheory.isLocalization_fractionRing_of_finite_polynomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:59:33.538797+00:00
-- url     : https://prove2.me/theorems/40961a48-f877-5496-b305-08359f6faf97
-- title:
--   Global Theory: is Localization fraction Ring of finite polynomial
-- statement:
--   The Global Theory construction uses the is Localization fraction Ring of finite polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinrankQuotientSpanModEqOne.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinrankQuotientSpanModEqOne.lean#L11-L32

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

theorem GlobalTheory.isLocalization_fractionRing_of_finite_polynomial (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k[X] A] [Module.Finite k[X] A] [FaithfulSMul k[X] A] :
    IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors k[X])) (FractionRing A) := by sorry
