-- Prove2me | Theorems.hex_03.hex_c7.Thm_GlobalTheory_mem_pow_of_intValuation_eq
-- name    : GlobalTheory.mem_pow_of_intValuation_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:51.585557+00:00
-- url     : https://prove2.me/theorems/03c7d178-8668-4d3f-b6c4-97127d34a14f
-- title:
--   Global Theory: mem pow of int Valuation eq
-- statement:
--   The Global Theory construction uses the mem pow of int Valuation eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrescribedValuationDifferenceElements.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrescribedValuationDifferenceElements.lean#L42-L48

import Mathlib
import Definitions.hex_0d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrescribedValuationDifferenceElements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain WithZero
open GlobalTheory

theorem GlobalTheory.mem_pow_of_intValuation_eq {A : Type} [CommRing A] [IsDedekindDomain A]
    (v : HeightOneSpectrum A) (x : A) (k : ℕ) (h : v.intValuation x = exp (-(k : ℤ))) :
    x ∈ v.asIdeal ^ k ∧ x ∉ v.asIdeal ^ (k + 1) := by sorry
