-- Prove2me | Theorems.hex_30.hex_9a.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_apply__4dbaf4c8a01d
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_apply__4dbaf4c8a01d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:20:51.992088+00:00
-- url     : https://prove2.me/theorems/309a7a77-f6ad-54b1-826d-dbd6f71751f1
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K casimir apply  4dbaf4c8a01d: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K casimir apply  4dbaf4c8a01d
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K casimir apply  4dbaf4c8a01d construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Tens K casimir apply  4dbaf4c8a01d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L27-L29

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_apply__4dbaf4c8a01d (E : Fin n → Fin n → Module.End ℂ M) (x : M) :
    casimir E x = ∑ a, ∑ b, E a b (E b a x) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«TensK».«casimir_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_apply__4dbaf4c8a01d
