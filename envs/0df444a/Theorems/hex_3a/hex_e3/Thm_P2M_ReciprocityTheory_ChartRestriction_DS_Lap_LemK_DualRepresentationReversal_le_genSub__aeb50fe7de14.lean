-- Prove2me | Theorems.hex_3a.hex_e3.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_le_genSub__aeb50fe7de14
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_le_genSub__aeb50fe7de14
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:10.045123+00:00
-- url     : https://prove2.me/theorems/3ae31f29-0327-53a6-8141-7a5ed89ab2cf
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Dual Representation Reversal le gen Sub  aeb50fe7de14: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Dual Representation Reversal le gen
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Dual Representation Reversal le gen Sub  aeb50fe7de14 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Dual Representation Reversal le gen Sub  aeb50fe7de14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/WeightVectorTensorEqDual.lean#L141-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/WeightVectorTensorEqDual.lean#L141-L142

import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RealSmulCj
import Definitions.hex_53.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_WeightVectorTensorEqDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix ComplexConjugate
open ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_le_genSub__aeb50fe7de14 {M : Type*} [AddCommGroup M] [Module ℂ M] (E : Fin n → Fin n → Module.End ℂ M)
    (S : Submodule ℂ M) : S ≤ genSub E S := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«DualRepresentationReversal».«le_genSub'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_le_genSub__aeb50fe7de14
