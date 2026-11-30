-- Prove2me | Theorems.hex_05.hex_43.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_toL2_eq_zero_of_eq_zero_on_UJset
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.toL2_eq_zero_of_eq_zero_on_UJset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:31:41.17093+00:00
-- url     : https://prove2.me/theorems/05433e97-f4ea-52dc-b865-2b4dbae9e135
-- title:
--   Lap: to L2 eq zero of eq zero on UJset
-- statement:
--   The Lap construction uses the to L2 eq zero of eq zero on UJset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ToL2EqZeroOfEqZeroOnUJset.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ToL2EqZeroOfEqZeroOnUJset.lean#L11-L19

import Definitions.hex_f9.hex_d3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_FinProj
import Definitions.hex_02.hex_05.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_FinFub
import Definitions.hex_68.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ToL2EqZeroOfEqZeroOnUJset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap

theorem ReciprocityTheory.ChartRestriction.DS.Lap.toL2_eq_zero_of_eq_zero_on_UJset {n : ℕ} (ε : Fin n → Bool) (F : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (hF : ∀ g ∈ UJset ε, F g = 0) : toL2 ε F = 0 := by sorry
