-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.GaussRep.phase_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:18:24.382007+00:00
-- url     : https://prove2.me/submissions/1dd0f8e1-7970-44f6-88a0-6809ed37c047

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_f1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AeEqIntegralGau

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.GaussRep
namespace GlobalTheory.CompanionTheory.Parseval.GaussRep
theorem _root_.solution (a g : ℂ) (ζ v z₀ z₁ : ℝ) :
    a * psiR (-z₁) * (g * Complex.exp (2 * Real.pi * Complex.I * ((ζ * (z₀ - v) : ℝ) : ℂ))) =
      g * psiR (ζ * v) * (a * Complex.exp (2 * Real.pi * Complex.I * ((ζ * z₀ + z₁ : ℝ) : ℂ))) := by
  have e : psiR (-z₁) * Complex.exp (2 * Real.pi * Complex.I * ((ζ * (z₀ - v) : ℝ) : ℂ)) =
      psiR (ζ * v) * Complex.exp (2 * Real.pi * Complex.I * ((ζ * z₀ + z₁ : ℝ) : ℂ)) := by
    unfold psiR
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination a * g * e
end GlobalTheory.CompanionTheory.Parseval.GaussRep
