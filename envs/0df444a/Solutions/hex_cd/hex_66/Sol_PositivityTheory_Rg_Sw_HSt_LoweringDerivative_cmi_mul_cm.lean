-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.LoweringDerivative.cmi_mul_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:58:41.68982+00:00
-- url     : https://prove2.me/submissions/31182147-b517-427b-92a6-640bb4487e88

import Definitions.hex_32.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_MultiplicityOneTestOperatorsAlt
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
import Definitions.hex_79.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_InGBlocks
import Definitions.hex_a0.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_InverseFirstBlockEqConjTranspose
import Theorems.hex_61.hex_21.Thm_PositivityTheory_Rg_Sw_LVs_cm_mul_cmi__6121a2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.LoweringDerivative
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt.LoweringDerivative
theorem _root_.solution : Cmi n * Cm n = 1 := mul_eq_one_comm.mp cm_mul_cmi
end PositivityTheory.Rg.Sw.HSt.LoweringDerivative
