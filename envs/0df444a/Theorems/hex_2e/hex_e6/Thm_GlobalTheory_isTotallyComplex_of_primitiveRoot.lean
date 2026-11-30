-- Prove2me | Theorems.hex_2e.hex_e6.Thm_GlobalTheory_isTotallyComplex_of_primitiveRoot
-- name    : GlobalTheory.isTotallyComplex_of_primitiveRoot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:28:47.599862+00:00
-- url     : https://prove2.me/theorems/2ee63964-4540-4ec6-92f4-4d07488ec79e
-- title:
--   Global Theory: is Totally Complex of primitive Root
-- statement:
--   The Global Theory construction uses the is Totally Complex of primitive Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsTotallyComplexOfPrimitiveRootThreeLe.lean#L6-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsTotallyComplexOfPrimitiveRootThreeLe.lean#L6-L22

import Mathlib
import Definitions.hex_01.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTotallyComplexOfPrimitiveRootThreeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GlobalTheory

theorem GlobalTheory.isTotallyComplex_of_primitiveRoot (K : Type) [Field K] [NumberField K] (ζ : K) (m : ℕ)
    (hζ : IsPrimitiveRoot ζ m) (hm : 3 ≤ m) : NumberField.IsTotallyComplex K := by sorry
