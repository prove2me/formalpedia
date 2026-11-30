-- Prove2me | Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn
-- name    : ReciprocityTheory.ChartRestriction.DS.rreg_isURepOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:30:21.098262+00:00
-- url     : https://prove2.me/theorems/20f616ff-4fa7-56e1-905f-fc0e18b50b30
-- title:
--   DS: rreg is URep On
-- statement:
--   The DS construction uses the rreg is URep On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/RregRep.lean#L118-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/RregRep.lean#L118-L150

import Definitions.hex_31.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SquareIntegrableInnerProduct
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.rreg_isURepOn (ε : Fin n → Bool) : IsURepOn (UJset ε) (rreg ε) := by sorry
