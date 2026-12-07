-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PerUAssembled.rtEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:38:00.01512+00:00
-- url     : https://prove2.me/submissions/f6104bca-ee87-4624-aa13-222f28edc90f

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_92.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateTermsVanish
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentOfParts
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUAssembled
namespace GlobalTheory.CompanionTheory.PerUAssembled
theorem _root_.solution (g : GL (Fin 3) ℝ) (X : M23) :
    rtEquiv g X = Matrix.of.symm (Matrix.of X * (g : Matrix (Fin 3) (Fin 3) ℝ)) := rfl
end GlobalTheory.CompanionTheory.PerUAssembled
