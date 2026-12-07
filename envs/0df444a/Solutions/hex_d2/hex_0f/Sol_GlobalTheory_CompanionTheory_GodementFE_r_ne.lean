-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.r_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:39.746719+00:00
-- url     : https://prove2.me/submissions/b65adc8b-06cb-467d-8d32-8c9e0152657a

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution (a : ℂˣ) : (((‖(a : ℂ)‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := by
  have h1 : (a : ℂ) ≠ 0 := a.ne_zero
  have h2 : ‖(a : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 h1
  exact_mod_cast pow_ne_zero 2 h2
end GlobalTheory.CompanionTheory.GodementFE
