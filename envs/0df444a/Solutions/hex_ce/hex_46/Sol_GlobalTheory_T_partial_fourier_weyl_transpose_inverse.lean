-- Prove2me | solution 1 for GlobalTheory.T.partial_fourier_weyl_transpose_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:18:00.464361+00:00
-- url     : https://prove2.me/submissions/5cb1fc0e-1d80-4e83-be51-6d2660f5b685

import Mathlib
import Definitions.hex_f2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverse
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_8c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverseStatement
import Theorems.hex_48.hex_c8.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h z : GL (Fin 2) F), dFT ψ Φ (tinv (dg2 (-1) (-1) * z)⁻¹ * w2 * h).val (((dg2 (-1) (-1) * z)⁻¹ : GL (Fin 2) F).val *ᵥ e1) = mp (GeneralLinearGroup.det z) (-2) * mp (GeneralLinearGroup.det h) (-2) * Rpart ψ (Pf Φ h z) := by
  first | exact @GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.main | exact GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.main | (intros; apply GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.main <;> assumption)
end _root_.GlobalTheory.T
