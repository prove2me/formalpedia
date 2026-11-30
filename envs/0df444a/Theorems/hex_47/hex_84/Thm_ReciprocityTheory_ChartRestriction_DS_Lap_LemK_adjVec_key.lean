-- Prove2me | Theorems.hex_47.hex_84.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_adjVec_key
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.adjVec_key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:39:16.553318+00:00
-- url     : https://prove2.me/theorems/47843eb7-c1dd-565d-8f88-381b5076df99
-- title:
--   Lem K: adj Vec key
-- statement:
--   The Lem K construction uses the adj Vec key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L190-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L190-L216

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
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {m : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.adjVec_key (E : Fin (m + 1) → Fin (m + 1) → Module.End ℂ M) (hE : IsGlRep E)
    (f : Fin (m + 1) → M) (ω : ℂ) :
    eeV E (adjVec E f ω) + ω • adjVec E f ω = fun b => Capelli.capelliC E ω (f b) := by sorry
