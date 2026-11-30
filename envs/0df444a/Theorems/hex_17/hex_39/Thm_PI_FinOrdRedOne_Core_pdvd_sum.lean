-- Prove2me | Theorems.hex_17.hex_39.Thm_PI_FinOrdRedOne_Core_pdvd_sum
-- name    : PI.FinOrdRedOne.Core.pdvd_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:30:48.353826+00:00
-- url     : https://prove2.me/theorems/173913eb-4242-4556-b72e-c368f6b40ef7
-- title:
--   Core: pdvd sum
-- statement:
--   The Core construction uses the pdvd sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FiniteOrderReduction/EqOneOfIsOfFinOrder.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FiniteOrderReduction/EqOneOfIsOfFinOrder.lean#L42-L44

import Mathlib
import Definitions.hex_6e.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteOrderReduction_EqOneOfIsOfFinOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FinOrdRedOne PI.FinOrdRedOne.Core
open Matrix Finset
variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

theorem PI.FinOrdRedOne.Core.pdvd_sum {q : R} {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix n n R)
    (h : ∀ i ∈ s, PDvd q k (f i)) : PDvd q k (∑ i ∈ s, f i) := by sorry
