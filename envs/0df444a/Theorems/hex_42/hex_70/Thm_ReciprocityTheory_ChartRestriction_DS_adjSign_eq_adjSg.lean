-- Prove2me | Theorems.hex_42.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_adjSign_eq_adjSg
-- name    : ReciprocityTheory.ChartRestriction.DS.adjSign_eq_adjSg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:49:01.254184+00:00
-- url     : https://prove2.me/theorems/4270cc6c-c561-5dae-b97c-795c2a2643cc
-- title:
--   DS: adj Sign eq adj Sg
-- statement:
--   The DS construction uses the adj Sign eq adj Sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/OccDAdjB.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/OccDAdjB.lean#L21-L23

import Definitions.hex_7f.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjA
import Definitions.hex_e7.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDTensKStable
import Definitions.hex_49.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjB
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
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.adjSign_eq_adjSg (ε : Fin n → Bool) (a b : Fin n) : adjSign ε a b = adjSg ε a * adjSg ε b := by sorry
