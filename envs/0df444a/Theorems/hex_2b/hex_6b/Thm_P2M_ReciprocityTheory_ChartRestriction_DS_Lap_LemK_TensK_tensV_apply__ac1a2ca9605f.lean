-- Prove2me | Theorems.hex_2b.hex_6b.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_tensV_apply__ac1a2ca9605f
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_tensV_apply__ac1a2ca9605f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:02:29.5285+00:00
-- url     : https://prove2.me/theorems/2b6b55de-5fd4-4c80-8da0-b7b01930fc05
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K tens V apply  ac1a2ca9605f: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K tens V apply  ac1a2ca9605f
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K tens V apply  ac1a2ca9605f construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K tens V apply  ac1a2ca9605f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L11-L13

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_tensV_apply__ac1a2ca9605f (E : Fin n → Fin n → Module.End ℂ M) (a b : Fin n) (f : Fin n → M) (c : Fin n) :
    tensV E a b f c = E a b (f c) + (if c = a then f b else 0) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«TensK».«tensV_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_tensV_apply__ac1a2ca9605f
