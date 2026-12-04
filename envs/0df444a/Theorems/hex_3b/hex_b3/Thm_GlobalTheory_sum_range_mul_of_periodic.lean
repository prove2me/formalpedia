-- Prove2me | Theorems.hex_3b.hex_b3.Thm_GlobalTheory_sum_range_mul_of_periodic
-- name    : GlobalTheory.sum_range_mul_of_periodic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:39:06.739555+00:00
-- url     : https://prove2.me/theorems/3bb322ef-3679-5845-b755-9f76e0e6dca4
-- title:
--   Global Theory: sum range mul of periodic
-- statement:
--   The Global Theory construction uses the sum range mul of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumValsQOfInvariant.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumValsQOfInvariant.lean#L8-L17

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_06.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRangeMulOfPeriodic
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumValsQOfInvariant
import Theorems.hex_53.hex_63.Thm_GlobalTheory_PeriodicSumShift_sum_range_mul_of_periodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open GlobalTheory

theorem GlobalTheory.sum_range_mul_of_periodic {K : Type} [Field K] (g : ℕ → K) (N : ℕ)
    (hg : ∀ i, g (N + i) = g i) (k : ℕ) :
    ∑ i ∈ Finset.range (N * k), g i = (k : K) * ∑ i ∈ Finset.range N, g i := by sorry
