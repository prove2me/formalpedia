-- Prove2me | Theorems.hex_1e.hex_bc.Thm_GlobalTheory_IdealZetaSum_sum_Ioc_rpow_neg_le
-- name    : GlobalTheory.IdealZetaSum.sum_Ioc_rpow_neg_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:29.846168+00:00
-- url     : https://prove2.me/theorems/1ebc5e55-2801-4733-9f28-250aad81d0e7
-- title:
--   Ideal Zeta Sum: sum Ioc rpow neg le
-- statement:
--   The Ideal Zeta Sum construction uses the sum Ioc rpow neg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumAbsNormRpowNegLeDedekindZetaBound.lean#L10-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumAbsNormRpowNegLeDedekindZetaBound.lean#L10-L37

import Mathlib
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_8c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIdealInClassOfNormLeSqrtDiscr
import Definitions.hex_08.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumAbsNormRpowNegLeDedekindZetaBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Finset
open scoped ArithmeticFunction.zeta
open GlobalTheory GlobalTheory.IdealZetaSum

theorem GlobalTheory.IdealZetaSum.sum_Ioc_rpow_neg_le {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (n : ℝ) ^ (-s) ≤ s / (s - 1) := by sorry
