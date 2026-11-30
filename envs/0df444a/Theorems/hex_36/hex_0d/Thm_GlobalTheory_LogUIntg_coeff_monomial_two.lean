-- Prove2me | Theorems.hex_36.hex_0d.Thm_GlobalTheory_LogUIntg_coeff_monomial_two
-- name    : GlobalTheory.LogUIntg.coeff_monomial_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:05:40.9118+00:00
-- url     : https://prove2.me/theorems/360db062-6bf0-4494-aac8-6eb78aed55f9
-- title:
--   Log UIntg: coeff monomial two
-- statement:
--   The Log UIntg construction uses the coeff monomial two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FactorialTruncatedLogAdditivityDefectCoeffDvd.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FactorialTruncatedLogAdditivityDefectCoeffDvd.lean#L19-L24

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU MvPolynomial Finset
open GlobalTheory GlobalTheory.LogUIntg

theorem GlobalTheory.LogUIntg.coeff_monomial_two (i j p q : ℕ) (c : ℤ) :
    coeff (Finsupp.single 0 i + Finsupp.single 1 j)
        (monomial (Finsupp.single (0 : Fin 2) p + Finsupp.single 1 q) c) =
      if p = i ∧ q = j then c else 0 := by sorry
