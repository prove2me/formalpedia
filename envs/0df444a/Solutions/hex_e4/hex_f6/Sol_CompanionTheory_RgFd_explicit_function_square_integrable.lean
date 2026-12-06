-- Prove2me | solution 1 for CompanionTheory.RgFd.explicit_function_square_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:15.762161+00:00
-- url     : https://prove2.me/submissions/d3b8c9c9-66a1-4115-bb9d-9c63ecd6b674

import Definitions.hex_76.hex_d4.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_NormIndOfSteps
import Mathlib
import Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
import Definitions.hex_38.hex_60.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CoefPow
import Definitions.hex_70.hex_36.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_ExplicitFunctionSquareIntegrable
import Theorems.hex_da.hex_e3.Thm_CompanionTheory_RgFd_psiNorm
import Theorems.hex_07.hex_70.Thm_CompanionTheory_RgFd_square_integrable_of_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgFd
open CompanionTheory.RgDs
namespace CompanionTheory.RgFd
theorem _root_.solution : ExplicitFunctionSquareIntegrable := square_integrable_of_norm psiNorm
end CompanionTheory.RgFd
