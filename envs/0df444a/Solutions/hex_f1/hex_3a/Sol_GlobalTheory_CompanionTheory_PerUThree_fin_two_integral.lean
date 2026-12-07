-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUThree.fin_two_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:37:50.705251+00:00
-- url     : https://prove2.me/submissions/500e5ca1-7265-405d-ae31-79228e9e49d7

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_d3.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentThirdPart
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
open scoped FourierTransform SchwartzMap RealInnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThree
namespace GlobalTheory.CompanionTheory.PerUThree
theorem _root_.solution (F : (Fin 2 → ℝ) → ℂ) (hF : Integrable (fun p : ℝ × ℝ => F ![p.1, p.2])) :
    ∫ x, F x = ∫ w : ℝ, ∫ x0 : ℝ, F ![x0, w] := by
  have hmp := (volume_preserving_finTwoArrow ℝ).symm
  rw [← hmp.integral_comp']
  exact integral_prod_symm (f := fun p : ℝ × ℝ => F ![p.1, p.2]) hF
end GlobalTheory.CompanionTheory.PerUThree
