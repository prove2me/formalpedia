-- Prove2me | solution 1 for GlobalTheory.T.inner_integral_eq_left_partial_fourier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:12.981263+00:00
-- url     : https://prove2.me/submissions/4cb99dd6-7bc7-49d1-b159-1271c582ff7a

import Mathlib
import Definitions.hex_b0.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralEqLeftPartialFourier
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralEqLeftPartialFourierStatement
import Theorems.hex_a1.hex_62.Thm_GlobalTheory_CompanionTheory_InnerIntegralLongWeyl_inner_integral_long_weyl_transpose_inv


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), ∀ (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (y h : GL (Fin 2) F), LFS.inn ψ Φ y⁻¹ (w3 * tinv (em h)) = Lpart ψ (Pf Φ h y) := by
  first | exact @GlobalTheory.CompanionTheory.InnerIntegralLongWeyl.inner_integral_long_weyl_transpose_inv | exact GlobalTheory.CompanionTheory.InnerIntegralLongWeyl.inner_integral_long_weyl_transpose_inv | (intros; apply GlobalTheory.CompanionTheory.InnerIntegralLongWeyl.inner_integral_long_weyl_transpose_inv <;> assumption)
end _root_.GlobalTheory.T
