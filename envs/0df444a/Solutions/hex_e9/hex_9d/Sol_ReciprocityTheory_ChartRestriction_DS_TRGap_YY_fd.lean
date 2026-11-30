-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.YY_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:48:07.024091+00:00
-- url     : https://prove2.me/submissions/eb4430a2-5ed8-4c9e-a51f-3da99015b9a3

import Definitions.hex_88.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TensFockInfPhysSub
import Definitions.hex_7e.hex_53.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ProjectionCommutesDerivedAction
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_eb.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LayerLeGeneratedTensorFock
import Theorems.hex_3e.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tensorFock_finiteDimensional
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {N : Type*} [AddCommGroup N] [Module ℂ N]
variable {E : Fin n → Fin n → Module.End ℂ N} {V : Submodule ℂ N}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (hVf : FiniteDimensional ℂ V) (J : ℕ) : FiniteDimensional ℂ (YY ε E V J) := by
  have h1 : FiniteDimensional ℂ (tensFock (n := n) (layer ε E V J)) :=
    tensorFock_finiteDimensional (finiteDimensional_layer hVf J)
  have h2 : FiniteDimensional ℂ (Y0 ε E V J) := Submodule.finiteDimensional_of_le inf_le_left
  unfold YY
  infer_instance
end ReciprocityTheory.ChartRestriction.DS.TRGap
