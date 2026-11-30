-- Prove2me | Theorems.hex_32.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_kd_skMat_injective
-- name    : ReciprocityTheory.ChartRestriction.DS.kd_skMat_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:29:27.106332+00:00
-- url     : https://prove2.me/theorems/32c82d58-6002-524a-a497-0aa350e3fa73
-- title:
--   DS: kd sk Mat injective
-- statement:
--   The DS construction uses the kd sk Mat injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/KDensB.lean#L195-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/KDensB.lean#L195-L206

import Definitions.hex_d3.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensA
import Definitions.hex_eb.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensB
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
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open Set Topology
variable {N : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.kd_skMat_injective : Function.Injective (skMat (N := N)) := by sorry
