-- Prove2me | solution 1 for GlobalTheory.standardCosocleGL_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T08:42:56.400777+00:00
-- url     : https://prove2.me/submissions/9182e0d5-bb19-4990-b61e-2665acd08584

import Mathlib
import Definitions.hex_01.hex_09.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_LanglandsMultisegmentsOfSeg
import Definitions.hex_d6.hex_54.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_GrothendieckRingPolynomialOfSeg
import Definitions.hex_d7.hex_93.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegmentRepresentation
import Definitions.hex_89.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StandardCosocleGLHolds
import Theorems.hex_2d.hex_93.Thm_CompanionTheory_Exh_standardCosocleGL_of_seg
import Theorems.hex_4d.hex_f2.Thm_CompanionTheory_RgGu_segmentRepresentation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.StandardCosocleGL :=
  CompanionTheory.Exh.standardCosocleGL_of_seg CompanionTheory.RgGu.segmentRepresentation
end GlobalTheory
