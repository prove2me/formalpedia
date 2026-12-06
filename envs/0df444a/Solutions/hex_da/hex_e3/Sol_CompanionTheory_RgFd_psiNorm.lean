-- Prove2me | solution 1 for CompanionTheory.RgFd.psiNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:44:39.326172+00:00
-- url     : https://prove2.me/submissions/3385e90d-3a03-42a9-abc3-79c227232feb

import Definitions.hex_76.hex_d4.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_NormIndOfSteps
import Mathlib
import Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
import Definitions.hex_38.hex_60.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CoefPow
import Definitions.hex_70.hex_36.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_ExplicitFunctionSquareIntegrable
import Theorems.hex_0e.hex_91.Thm_CompanionTheory_RgFd_coefPow
import Theorems.hex_eb.hex_24.Thm_CompanionTheory_RgFd_normInd_of_steps
import Theorems.hex_80.hex_56.Thm_CompanionTheory_RgFd_psiNorm_of
import Theorems.hex_aa.hex_ad.Thm_GlobalTheory_CompanionTheory_RgFdNorm_norm_induction_of_estimates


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
theorem _root_.solution : PsiNorm := psiNorm_of (normInd_of_steps coefPow GlobalTheory.CompanionTheory.RgFdNorm.norm_induction_of_estimates)
end CompanionTheory.RgFd
