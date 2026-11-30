-- Prove2me | Theorems.hex_33.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_gMat_add
-- name    : ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.gMat_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:55:52.914146+00:00
-- url     : https://prove2.me/theorems/33e728ac-08e6-5d76-ad1d-16dabac6f070
-- title:
--   Omega PQAux: g Mat add
-- statement:
--   The Omega PQAux construction uses the g Mat add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQB.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQB.lean#L64-L67

import Definitions.hex_81.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQA
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_57.hex_80.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQB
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n P Q : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.gMat_add {ε : Fin n → Bool} (s t : GCo ε) : gMat (s + t) = gMat s + gMat t := by sorry
