-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.gaussA_cint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:24:50.470123+00:00
-- url     : https://prove2.me/submissions/3e534c12-9fa7-4350-949b-57357bc4a0d9

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_aa.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_GaussA
import Theorems.hex_47.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_gaussA_real_int
import Theorems.hex_0c.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_gaussA_cfun_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Set
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution : Integrable (fun z : ℂ => Real.exp (-‖z‖ ^ 2)) := by
  rw [gaussA_cfun_eq, Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  exact Integrable.mul_prod gaussA_real_int gaussA_real_int
end ReciprocityTheory.ChartRestriction.DS
