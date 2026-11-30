-- Prove2me | Theorems.hex_33.hex_ab.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_tensV__679632cf980c
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_tensV__679632cf980c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:02.58176+00:00
-- url     : https://prove2.me/theorems/33abc696-9fc5-5c4e-bf1e-bb4646bb57a7
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K casimir tens V  679632cf980c: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K casimir tens V  679632cf980c
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K casimir tens V  679632cf980c construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K casimir tens V  679632cf980c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L61-L68

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_ff.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CasimirTensVd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS Finset
open ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TensK
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_tensV__679632cf980c (E : Fin n → Fin n → Module.End ℂ M) (f : Fin n → M) :
    casimir (tensV E) f = (fun c => casimir E (f c)) + (n : ℂ) • f + (2 : ℂ) • eeV E f := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«TensK».«casimir_tensV'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_tensV__679632cf980c
