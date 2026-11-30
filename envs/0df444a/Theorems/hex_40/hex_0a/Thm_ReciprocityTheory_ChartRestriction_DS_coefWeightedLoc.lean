-- Prove2me | Theorems.hex_40.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_coefWeightedLoc
-- name    : ReciprocityTheory.ChartRestriction.DS.coefWeightedLoc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:48:19.64494+00:00
-- url     : https://prove2.me/theorems/400a02a9-1aa6-5ae9-9434-3051d0b4e6a3
-- title:
--   DS: coef Weighted Loc
-- statement:
--   The DS construction uses the coef Weighted Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefLoc.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefLoc.lean#L23-L27

import Definitions.hex_6e.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefWeightedG
import Definitions.hex_b7.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefLocGap
import Definitions.hex_c8.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS

theorem ReciprocityTheory.ChartRestriction.DS.coefWeightedLoc : CoefWeightedLoc := by sorry
