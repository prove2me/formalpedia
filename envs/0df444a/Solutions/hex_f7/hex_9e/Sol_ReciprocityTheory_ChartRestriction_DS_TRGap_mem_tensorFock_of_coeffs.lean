-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.mem_tensorFock_of_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:24:00.462234+00:00
-- url     : https://prove2.me/submissions/04efb706-dd01-41c7-ad5f-b7ff0b661039

import Definitions.hex_87.hex_4a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SignedActionTensor
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_78.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBasic
import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
import Theorems.hex_ab.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tmul_mem_tensorFock
import Theorems.hex_ec.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_tcoef_expand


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
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {S : Submodule ℂ N} {y : TensorProduct ℂ N (Fock n)}
    (hy : ∀ s, tcoef ((fockBasis n).coord s) y ∈ S) : y ∈ tensFock S := by
  rw [tcoef_expand y]
  exact Submodule.sum_mem _ fun s _ => tmul_mem_tensorFock (hy s) _
end ReciprocityTheory.ChartRestriction.DS.TRGap
