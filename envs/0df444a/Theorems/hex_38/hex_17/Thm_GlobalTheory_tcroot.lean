-- Prove2me | Theorems.hex_38.hex_17.Thm_GlobalTheory_tcroot
-- name    : GlobalTheory.tcroot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:01:48.303852+00:00
-- url     : https://prove2.me/theorems/38175929-7dce-4e29-b8c6-23befd33a061
-- title:
--   Global Theory: tcroot
-- statement:
--   The Global Theory construction uses the tcroot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsTotallyComplexOfPrimitiveRootThreeLe.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsTotallyComplexOfPrimitiveRootThreeLe.lean#L24-L26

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

theorem GlobalTheory.tcroot : ∀ (K : Type) [Field K] [NumberField K] (ζ : K) (m : ℕ), IsPrimitiveRoot ζ m → 3 ≤ m →
    NumberField.IsTotallyComplex K := by sorry
