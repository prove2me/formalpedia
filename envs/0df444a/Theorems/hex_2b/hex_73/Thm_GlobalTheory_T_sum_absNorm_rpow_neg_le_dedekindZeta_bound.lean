-- Prove2me | Theorems.hex_2b.hex_73.Thm_GlobalTheory_T_sum_absNorm_rpow_neg_le_dedekindZeta_bound
-- name    : GlobalTheory.T.sum_absNorm_rpow_neg_le_dedekindZeta_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:03:13.254782+00:00
-- url     : https://prove2.me/theorems/2b73b571-5b36-4ce5-ad41-3b1697292ca5
-- title:
--   T: sum abs Norm rpow neg le dedekind Zeta bound
-- statement:
--   The T construction uses the sum abs Norm rpow neg le dedekind Zeta bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumAbsNormRpowNegLeDedekindZetaBoundStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumAbsNormRpowNegLeDedekindZetaBoundStatement.lean#L6-L7

import Mathlib
import Definitions.hex_08.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumAbsNormRpowNegLeDedekindZetaBound
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumAbsNormRpowNegLeDedekindZetaBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Finset
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_absNorm_rpow_neg_le_dedekindZeta_bound : ∀ (K : Type) [Field K] [NumberField K] (s : ℝ), 1 < s → ∀ (S : Finset (Ideal (𝓞 K))), (∀ I ∈ S, I ≠ ⊥) → ∑ I ∈ S, (Ideal.absNorm I : ℝ) ^ (-s) ≤ (s / (s - 1)) ^ Module.finrank ℚ K := by sorry
