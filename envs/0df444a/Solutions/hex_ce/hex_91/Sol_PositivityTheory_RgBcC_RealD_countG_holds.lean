-- Prove2me | solution 1 for PositivityTheory.RgBcC.RealD.countG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:10:48.213127+00:00
-- url     : https://prove2.me/submissions/03c4924a-6fe2-41d0-a842-237b480ae3b5

import Definitions.hex_ef.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_DiracOfDiracZeroModule
import Definitions.hex_43.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalMemUnitary
import Definitions.hex_45.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSqLeDominantRearrangement
import Definitions.hex_50.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestTermLemmaReal
import Definitions.hex_9a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_N2TopReal
import Definitions.hex_c2.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_DiracInequalityKTypes
import Theorems.hex_83.hex_16.Thm_GlobalTheory_CompanionTheory_RealCountG_countG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
namespace PositivityTheory.RgBcC.RealD
theorem _root_.solution : CountG := GlobalTheory.CompanionTheory.RealCountG.countG
end PositivityTheory.RgBcC.RealD
