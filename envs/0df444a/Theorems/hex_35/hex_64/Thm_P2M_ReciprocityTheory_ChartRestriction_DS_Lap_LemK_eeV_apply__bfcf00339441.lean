-- Prove2me | Theorems.hex_35.hex_64.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_eeV_apply__bfcf00339441
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_eeV_apply__bfcf00339441
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:41:42.476434+00:00
-- url     : https://prove2.me/theorems/3564f394-c60c-5b0a-bfe6-74386d4c8a93
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K ee V apply  bfcf00339441: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K ee V apply  bfcf00339441
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K ee V apply  bfcf00339441 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K ee V apply  bfcf00339441 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L170-L172

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_eeV_apply__bfcf00339441 {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ} (E : Fin n → Fin n → Module.End ℂ M)
    (g : Fin n → M) (d : Fin n) : eeV E g d = ∑ c, E c d (g c) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«eeV_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_eeV_apply__bfcf00339441
