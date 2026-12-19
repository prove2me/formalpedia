-- Prove2me | solution 1 for CompanionTheory.Exh.langlandsMultisegments_of_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T09:47:02.781438+00:00
-- url     : https://prove2.me/submissions/1c3f55ec-13d7-4562-9e32-01be1019b472

import Definitions.hex_ae.hex_ed.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_ExhaustionOfThree
import Definitions.hex_20.hex_43.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EmbeddingMiddleFactorTriple
import Definitions.hex_aa.hex_86.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_LUnlinkedIrrOfSeg
import Definitions.hex_01.hex_09.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_LanglandsMultisegmentsOfSeg
import Theorems.hex_9a.hex_d5.Thm_CompanionTheory_Exh_langlandsExhaustionGL_of_seg
import Theorems.hex_0a.hex_46.Thm_CompanionTheory_Exh_lUnlinkedIrr_of_seg
import Theorems.hex_a7.hex_e6.Thm_CompanionTheory_Exh_multisegments_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Exh
namespace CompanionTheory.Exh
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) : GlobalTheory.Published.LanglandsMultisegments :=
  multisegments_of hZ (lUnlinkedIrr_of_seg hZ) (langlandsExhaustionGL_of_seg hZ)
end CompanionTheory.Exh
