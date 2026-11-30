-- Prove2me | Theorems.hex_33.hex_c6.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_tensVd_apply__79ad521b8d45
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_tensVd_apply__79ad521b8d45
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:41:43.430577+00:00
-- url     : https://prove2.me/theorems/33c6f73e-9981-508a-bd9b-faa09bf6c4dd
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas tens Vd apply  79ad521b8d45: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas tens Vd apply  79ad52
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas tens Vd apply  79ad521b8d45 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K Twisted Dual Lemmas tens Vd apply  79ad521b8d45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensVdApply.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensVdApply.lean#L22-L25

import Definitions.hex_d4.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CompRevRev
import Definitions.hex_ff.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensVdApply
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_tensVd_apply__79ad521b8d45 (E : Fin n → Fin n → Module.End ℂ M) (a b : Fin n) (f : Fin n → M) (c : Fin n) :
    tensVd E a b f c = E a b (f c) - (if c = b then f a else 0) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«TwistedDualLemmas».«tensVd_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_tensVd_apply__79ad521b8d45
