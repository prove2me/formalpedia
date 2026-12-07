-- Prove2me | solution 1 for GlobalTheory.T.lintegral_bounded_modulus_power_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:23.571291+00:00
-- url     : https://prove2.me/submissions/b3ea00ee-4ca6-4a58-a85c-3c8bc47d62f2

import Mathlib
import Definitions.hex_c2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedModulusPowerFinite
import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_61.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedModulusPowerFiniteStatement
import Theorems.hex_20.hex_08.Thm_GlobalTheory_CompanionTheory_MHInt_lintegral_indicator_modulus_rpow_lt_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ForS fun F _ _ _ _ _ _ _ => ∀ B e : ℝ, 0 < e →
  ∫⁻ a : Fˣ, Set.indicator {a : Fˣ | (modulus (a : F) : ℝ) ≤ B} (fun a => ENNReal.ofReal ((modulus (a : F) : ℝ) ^ e)) a ∂multHaar F < ⊤ := by
  first | exact @GlobalTheory.CompanionTheory.MHInt.lintegral_indicator_modulus_rpow_lt_top | exact GlobalTheory.CompanionTheory.MHInt.lintegral_indicator_modulus_rpow_lt_top | (intros; apply GlobalTheory.CompanionTheory.MHInt.lintegral_indicator_modulus_rpow_lt_top <;> assumption)
end _root_.GlobalTheory.T
