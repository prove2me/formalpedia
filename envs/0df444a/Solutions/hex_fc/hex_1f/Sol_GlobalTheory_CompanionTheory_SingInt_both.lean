-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SingInt.both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:12.292284+00:00
-- url     : https://prove2.me/submissions/f1c545ef-2d35-4162-8336-e83411e620e5

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Definitions.hex_80.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnModulusPowBall
import Definitions.hex_22.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedRegionDetPowLtTop
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_9f.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralDetSecondVectorFinite
import Theorems.hex_0f.hex_82.Thm_GlobalTheory_CompanionTheory_SingInt_measurable_Ib
import Theorems.hex_91.hex_5b.Thm_GlobalTheory_CompanionTheory_SingInt_measurable_Pw
import Theorems.hex_62.hex_18.Thm_GlobalTheory_CompanionTheory_SingInt_Pw_neg
import Theorems.hex_9e.hex_b4.Thm_GlobalTheory_CompanionTheory_SingInt_half
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SingInt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.SingInt
theorem _root_.solution (μ : Measure F) [μ.IsAddHaarMeasure] (R e : ℝ) (r : Fin 2 → F) (h0 : r 0 ≠ 0)
    (h1 : r 1 ≠ 0) :
    ∫⁻ b, ∫⁻ a, Ib R a * (Ib R b * Pw e (a * r 1 - b * r 0)) ∂μ ∂μ ≤
      ENNReal.ofReal (mx r ^ e) * (∫⁻ z, (Bl F R).indicator (Pw e) z ∂μ) * μ (Bl F R) := by
  rcases le_total (modulus (r 0) : ℝ) (modulus (r 1)) with h | h
  · have hm : mx r = modulus (r 1) := max_eq_right h
    rw [hm]
    exact half μ R e h1 h
  · have hm : mx r = modulus (r 0) := max_eq_left h
    rw [hm]
    have hmeas : Measurable (Function.uncurry fun b a : F =>
        Ib R a * (Ib R b * Pw e (a * r 1 - b * r 0))) := by
      have h3 : Measurable fun p : F × F => p.2 * r 1 - p.1 * r 0 := by fun_prop
      exact ((measurable_Ib R).comp measurable_snd).mul
        (((measurable_Ib R).comp measurable_fst).mul ((measurable_Pw e).comp h3))
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    refine le_trans (le_of_eq ?_) (half μ R e h0 h)
    refine lintegral_congr fun a => lintegral_congr fun b => ?_
    rw [← Pw_neg e (a * r 1 - b * r 0), neg_sub, mul_left_comm]
end GlobalTheory.CompanionTheory.SingInt
