-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.YY_le_genSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:52:05.586312+00:00
-- url     : https://prove2.me/submissions/3c7bcf20-0561-4c84-8520-68ee28b0c99c

import Definitions.hex_88.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TensFockInfPhysSub
import Definitions.hex_7e.hex_53.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ProjectionCommutesDerivedAction
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_eb.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LayerLeGeneratedTensorFock
import Theorems.hex_ab.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_dD_tensFock
import Theorems.hex_52.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_dD_physSub
import Theorems.hex_b8.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_layer_le_generated_tensorFock
import Theorems.hex_ea.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_generatedSub_stable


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
theorem _root_.solution (J : ℕ) : YY ε E V J ≤ tensFock (n := n) (genSub E V) ⊓ physicalSubspace ε := by
  refine sup_le (layer_le_generated_tensorFock J) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy' := layer_le_generated_tensorFock J hy
  exact ⟨dD_tensFock (fun a b v hv => generatedSub_stable E V a b hv) hy'.1, dD_physSub E hy'.2⟩
end ReciprocityTheory.ChartRestriction.DS.TRGap
