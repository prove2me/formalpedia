-- Prove2me | solution 2 for ReciprocityTheory.AnForm.M.projLineChart0_source
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:11.656456+00:00
-- url     : https://prove2.me/submissions/418a60b0-5ccf-485c-9bb1-6b183ffc1d3e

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
theorem solution : projectiveLineChartAtZero.source = Set.range ((↑) : ℂ → OnePoint ℂ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
