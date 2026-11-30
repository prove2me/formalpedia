-- Prove2me | Theorems.hex_47.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_gaussA_real_int
-- name    : ReciprocityTheory.ChartRestriction.DS.gaussA_real_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:58:28.939964+00:00
-- url     : https://prove2.me/theorems/47a07edf-a5ee-5af5-b92b-73a8ee43c184
-- title:
--   DS: gauss A real int
-- statement:
--   The DS construction uses the gauss A real int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/GaussA.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/GaussA.lean#L18-L19

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_aa.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_GaussA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Set
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS

theorem ReciprocityTheory.ChartRestriction.DS.gaussA_real_int : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by sorry
