-- Prove2me | Theorems.hex_1d.hex_05.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_eeV_apply__dfa6054e04b2
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_eeV_apply__dfa6054e04b2
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:13:18.069523+00:00
-- url     : https://prove2.me/theorems/1d05fdb5-f229-4235-8458-fe78c986e7a7
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Capelli ee V apply  dfa6054e04b2: P2 M Reciprocity Theory Chart Restriction DS Lap Capelli ee V apply  dfa6054e04b2
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Capelli ee V apply  dfa6054e04b2 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Capelli ee V apply  dfa6054e04b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/CapelliIdentity/Tensor.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/CapelliIdentity/Tensor.lean#L23-L25

import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_22.hex_cd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Tensor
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
open ReciprocityTheory.ChartRestriction.DS
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_eeV_apply__dfa6054e04b2 {n : ℕ} (E : Fin n → Fin n → Module.End ℂ M) (f : Fin n → M) (b : Fin n) :
    eeV E f b = ∑ a, E a b (f a) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«Capelli».«eeV_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_eeV_apply__dfa6054e04b2
