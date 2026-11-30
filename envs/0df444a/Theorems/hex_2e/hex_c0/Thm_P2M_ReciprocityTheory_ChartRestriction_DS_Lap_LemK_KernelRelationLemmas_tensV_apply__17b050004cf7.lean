-- Prove2me | Theorems.hex_2e.hex_c0.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_tensV_apply__17b050004cf7
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_tensV_apply__17b050004cf7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:21:13.087903+00:00
-- url     : https://prove2.me/theorems/2ec01f1d-104e-50dd-8b4e-869a5662d4ff
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas tens V apply  17b050004cf7: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas tens V apply  17
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas tens V apply  17b050004cf7 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Kernel Relation Lemmas tens V apply  17b050004cf7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L104-L108

import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
import Definitions.hex_bc.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestWeightLiftLemmas
import Theorems.hex_2b.hex_6b.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_tensV_apply__ac1a2ca9605f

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
variable (V : Submodule ℂ M)
variable (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (hV : IsKStableSub ε E V)

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_tensV_apply__17b050004cf7 (E : Fin n → Fin n → Module.End ℂ M) (a b : Fin n) (f : Fin n → M) (d : Fin n) :
    tensV E a b f d = E a b (f d) + if d = a then f b else 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«KernelRelationLemmas».«tensV_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_tensV_apply__17b050004cf7
