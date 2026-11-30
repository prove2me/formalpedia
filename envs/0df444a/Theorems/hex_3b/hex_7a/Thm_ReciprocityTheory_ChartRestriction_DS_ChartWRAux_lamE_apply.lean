-- Prove2me | Theorems.hex_3b.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_ChartWRAux_lamE_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.ChartWRAux.lamE_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:51.919109+00:00
-- url     : https://prove2.me/theorems/3b7ac349-1c42-5b51-aa5d-001a74982197
-- title:
--   Chart WRAux: lam E apply
-- statement:
--   The Chart WRAux construction uses the lam E apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/ChartWRA.lean#L181-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/ChartWRA.lean#L181-L181

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_6e.hex_0a.Def_Lemmata_CurryModusPonens_CurryMp
import Definitions.hex_78.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_ChartWRA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Set
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.ChartWRAux
variable {N : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.ChartWRAux.volTri
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.ChartWRAux.volUCo

theorem ReciprocityTheory.ChartRestriction.DS.ChartWRAux.lamE_apply (p : UCo N × TriCo N) : lamE p = lam p := by sorry
