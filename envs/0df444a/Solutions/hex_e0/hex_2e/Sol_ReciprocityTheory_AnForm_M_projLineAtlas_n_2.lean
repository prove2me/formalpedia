-- Prove2me | solution 2 for ReciprocityTheory.AnForm.M.projLineAtlas_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:38.922796+00:00
-- url     : https://prove2.me/submissions/d10a85ed-0e61-4a7f-b8dc-9ce1d23bc609

import Definitions.hex_27.hex_51.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffOnFubiniStudyProfileInvNormSqFirst
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory OnePoint Filter Topology
noncomputable section
theorem solution : p1.n = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
