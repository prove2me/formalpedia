-- Prove2me | solution 1 for PositivityTheory.RgFd.explicit_function_square_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:56:49.341677+00:00
-- url     : https://prove2.me/submissions/e40f863e-b00b-405c-adba-703bca025dff

import Definitions.hex_63.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_NormIndOfSteps
import Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
import Definitions.hex_8a.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CoefPow
import Definitions.hex_06.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_ExplicitFunctionSquareIntegrable
import Theorems.hex_4f.hex_50.Thm_PositivityTheory_RgFd_psiNorm
import Theorems.hex_b9.hex_d4.Thm_PositivityTheory_RgFd_square_integrable_of_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgFd
open PositivityTheory.RgDs
namespace PositivityTheory.RgFd
theorem _root_.solution : ExplicitFunctionSquareIntegrable := square_integrable_of_norm psiNorm
end PositivityTheory.RgFd
