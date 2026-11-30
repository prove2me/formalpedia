-- Prove2me | Theorems.hex_3b.hex_08.Thm_GlobalTheory_IdealZetaSum_sum_absNorm_rpow_neg_le
-- name    : GlobalTheory.IdealZetaSum.sum_absNorm_rpow_neg_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:55:35.356802+00:00
-- url     : https://prove2.me/theorems/3b08b066-1440-5e81-a77a-7ddf4f63e04f
-- title:
--   Ideal Zeta Sum: sum abs Norm rpow neg le
-- statement:
--   The Ideal Zeta Sum construction uses the sum abs Norm rpow neg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumAbsNormRpowNegLeDedekindZetaBound.lean#L75-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumAbsNormRpowNegLeDedekindZetaBound.lean#L75-L97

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

theorem GlobalTheory.IdealZetaSum.sum_absNorm_rpow_neg_le : ∀ (K : Type) [Field K] [NumberField K] (s : ℝ), 1 < s →
    ∀ (S : Finset (Ideal (𝓞 K))), (∀ I ∈ S, I ≠ ⊥) →
      ∑ I ∈ S, (Ideal.absNorm I : ℝ) ^ (-s) ≤ (s / (s - 1)) ^ Module.finrank ℚ K := by sorry
