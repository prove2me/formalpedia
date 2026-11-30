-- Prove2me | Theorems.hex_10.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_mem_highestWeightSub_iff
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.mem_highestWeightSub_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:35:20.684153+00:00
-- url     : https://prove2.me/theorems/100312e6-6b6d-5978-b1fe-cb211ce180fd
-- title:
--   TRGap: mem highest Weight Sub iff
-- statement:
--   The TRGap construction uses the mem highest Weight Sub iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/SignedActionTensor.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/SignedActionTensor.lean#L20-L28

import Definitions.hex_88.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CoordSpan
import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_87.hex_4a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SignedActionTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.mem_highestWeightSub_iff (ε : Fin n → Bool) (F : Fin n → Fin n → Module.End ℂ W) (γ : Fin n → ℝ) (x : W) :
    x ∈ khwSub ε F γ ↔ IsKHWVec ε F γ x := by sorry
