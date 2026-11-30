-- Prove2me | Theorems.hex_3d.hex_e0.Thm_ReciprocityTheory_ChartRestriction_DS_HW_highest_weight_exists
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.highest_weight_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:37:20.934055+00:00
-- url     : https://prove2.me/theorems/3de0e6bc-ddfc-5917-a6ca-f66f415434d0
-- title:
--   HW: highest weight exists
-- statement:
--   The HW construction uses the highest weight exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/HWExists.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/HWExists.lean#L30-L41

import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_15.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HWExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7

theorem ReciprocityTheory.ChartRestriction.DS.HW.highest_weight_exists : HighestWeightExistsBody := by sorry
