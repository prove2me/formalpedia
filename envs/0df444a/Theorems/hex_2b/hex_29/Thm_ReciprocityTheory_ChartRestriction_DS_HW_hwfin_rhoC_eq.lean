-- Prove2me | Theorems.hex_2b.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hwfin_rhoC_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.hwfin_rhoC_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:36:20.468571+00:00
-- url     : https://prove2.me/theorems/2b296471-b84d-5b8a-b69a-8828ed1215f8
-- title:
--   HW: hwfin rho C eq
-- statement:
--   The HW construction uses the hwfin rho C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/Finrank.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/Finrank.lean#L14-L14

import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Definitions.hex_87.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Finrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.HW.hwfin_rhoC_eq (ε : Fin n → Bool) : Formalism.REAL.rhoC ε = rhoC ε := by sorry
