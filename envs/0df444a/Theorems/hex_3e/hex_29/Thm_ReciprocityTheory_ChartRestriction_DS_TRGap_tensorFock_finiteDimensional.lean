-- Prove2me | Theorems.hex_3e.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tensorFock_finiteDimensional
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.tensorFock_finiteDimensional
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:09:37.264146+00:00
-- url     : https://prove2.me/theorems/3e29a9cd-5147-56e8-9e68-db6f3030617e
-- title:
--   TRGap: tensor Fock finite Dimensional
-- statement:
--   The TRGap construction uses the tensor Fock finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemTensorFockOfCoeffs.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemTensorFockOfCoeffs.lean#L151-L154

import Definitions.hex_87.hex_4a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SignedActionTensor
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_78.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBasic
import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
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
variable {N : Type*} [AddCommGroup N] [Module ℂ N]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.tensorFock_finiteDimensional {S : Submodule ℂ N} (hS : FiniteDimensional ℂ S) :
    FiniteDimensional ℂ (tensFock (n := n) S) := by sorry
