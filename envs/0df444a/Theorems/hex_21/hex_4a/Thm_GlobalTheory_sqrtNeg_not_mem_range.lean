-- Prove2me | Theorems.hex_21.hex_4a.Thm_GlobalTheory_sqrtNeg_not_mem_range
-- name    : GlobalTheory.sqrtNeg_not_mem_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:03:37.715455+00:00
-- url     : https://prove2.me/theorems/214a0392-cd4b-4a25-8b79-43a339bcb664
-- title:
--   Global Theory: sqrt Neg not mem range
-- statement:
--   The Global Theory construction uses the sqrt Neg not mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuadraticFieldDiscPrimeThreeModFour.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuadraticFieldDiscPrimeThreeModFour.lean#L9-L17

import Mathlib
import Definitions.hex_e1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsIsKroneckerCharOfDiscr
import Definitions.hex_7a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuadraticFieldDiscPrimeThreeModFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Polynomial
open GlobalTheory
open NumberField IntermediateField Polynomial

theorem GlobalTheory.sqrtNeg_not_mem_range {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (q : ℕ) (hq : 0 < q) (x : K) (hx : x ^ 2 = -(q : K)) : x ∉ (algebraMap ℚ K).range := by sorry
