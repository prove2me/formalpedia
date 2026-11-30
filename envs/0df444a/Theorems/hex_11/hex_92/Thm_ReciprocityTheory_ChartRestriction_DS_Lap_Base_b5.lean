-- Prove2me | Theorems.hex_11.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_b5
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.b5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:09:41.703376+00:00
-- url     : https://prove2.me/theorems/11923eba-993c-5fd8-917e-43fb69d12ae3
-- title:
--   Base: b5
-- statement:
--   The Base construction uses the b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/B5.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/B5.lean#L8-L8

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_d1.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_LieExponentialMajorantHolds
import Definitions.hex_67.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_B5
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.b5 : CayleyMajorantBound := by sorry
