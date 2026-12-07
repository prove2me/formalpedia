-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUThree.psi_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:38:35.719322+00:00
-- url     : https://prove2.me/submissions/3b6084e8-5947-4082-b7de-414a2d0b4d45

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_d3.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentThirdPart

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
open scoped FourierTransform SchwartzMap RealInnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThree
namespace GlobalTheory.CompanionTheory.PerUThree
theorem _root_.solution (x : ℝ) : ‖psiR x‖ = 1 := by
  have : -2 * (Real.pi : ℂ) * I * x = ((-2 * Real.pi * x : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [psiR, this, Complex.norm_exp_ofReal_mul_I]
end GlobalTheory.CompanionTheory.PerUThree
