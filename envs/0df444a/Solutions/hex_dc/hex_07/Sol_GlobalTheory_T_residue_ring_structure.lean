-- Prove2me | solution 1 for GlobalTheory.T.residue_ring_structure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:23:38.341711+00:00
-- url     : https://prove2.me/submissions/c092c785-781c-4063-8d9d-72c154fabb15

import Mathlib
import Definitions.hex_1a.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueRingStructure
import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_ef.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueRingStructureStatement
import Theorems.hex_85.hex_cb.Thm_GlobalTheory_CompanionTheory_RvRingPf_rvRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.RvRing := by
  first | exact @GlobalTheory.CompanionTheory.RvRingPf.rvRing | exact GlobalTheory.CompanionTheory.RvRingPf.rvRing | (intros; apply GlobalTheory.CompanionTheory.RvRingPf.rvRing <;> assumption)
end _root_.GlobalTheory.T
