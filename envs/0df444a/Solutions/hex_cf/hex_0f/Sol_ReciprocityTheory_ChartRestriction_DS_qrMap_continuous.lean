-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.qrMap_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:44:44.203806+00:00
-- url     : https://prove2.me/submissions/0fbeafc9-5e7c-4727-8301-249d115af04d

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_d9.hex_91.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
import Theorems.hex_90.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_upMat_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution : Continuous (qrMap (N := N)) := by
  show Continuous fun kt : UNgrp N × TriCo N => toM kt.1 * upMat kt.2
  exact ((Units.continuous_val.comp continuous_subtype_val).comp continuous_fst).matrix_mul
    (qrA_upMat_continuous.comp continuous_snd)
end ReciprocityTheory.ChartRestriction.DS
