-- Prove2me | Theorems.hex_02.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_aux_statement_19
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.aux_statement_19
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:39:23.282127+00:00
-- url     : https://prove2.me/theorems/02faaeea-aba5-54ae-ace2-e3d8995c4e34
-- title:
--   Lem K: aux statement 19
-- statement:
--   The Lem K construction uses the aux statement 19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootNonneg.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootNonneg.lean#L110-L117

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_04.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchPhiOneApply
import Mathlib
import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.aux_statement_19 {β : Fin n → ℝ} (h0 : ∀ k, 0 ≤ kirrPs k β) (h1 : ∀ k, kirrPs k β ≤ 1)
    (a : Fin n) : -1 ≤ β a ∧ β a ≤ 1 := by sorry
