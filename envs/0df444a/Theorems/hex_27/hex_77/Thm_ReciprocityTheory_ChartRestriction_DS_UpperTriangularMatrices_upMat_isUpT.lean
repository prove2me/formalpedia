-- Prove2me | Theorems.hex_27.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_UpperTriangularMatrices_upMat_isUpT
-- name    : ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices.upMat_isUpT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:15:59.565893+00:00
-- url     : https://prove2.me/theorems/2777f775-4d37-4719-aba6-b6b56d882b3b
-- title:
--   Upper Triangular Matrices: up Mat is Up T
-- statement:
--   The Upper Triangular Matrices construction uses the up Mat is Up T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriHaarA.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriHaarA.lean#L15-L17

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_28.hex_05.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaarA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices.upMat_isUpT (t : TriCo N) : IsUpT (upMat t) := by sorry
