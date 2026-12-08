-- Prove2me | solution 3 for ReciprocityTheory.AnForm.M.projLineChart0_source
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:39:07.121498+00:00
-- url     : https://prove2.me/submissions/4b07bf3a-fa92-43a2-be7c-2ffab3523d0a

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold OnePoint; first | rfl | ring | abel | norm_num | simp_all | grind)
