-- Prove2me | Theorems.hex_3e.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_skMat_conjTranspose_om
-- name    : ReciprocityTheory.ChartRestriction.DS.skMat_conjTranspose_om
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:00:29.497973+00:00
-- url     : https://prove2.me/theorems/3e0617d4-0e5e-515c-b181-acbd392fcd01
-- title:
--   DS: sk Mat conj Transpose om
-- statement:
--   The DS construction uses the sk Mat conj Transpose om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaA.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaA.lean#L42-L53

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_bb.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaA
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
variable {N : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.skMat_conjTranspose_om (x : UCo N) : (skMat x)ᴴ = -skMat x := by sorry
