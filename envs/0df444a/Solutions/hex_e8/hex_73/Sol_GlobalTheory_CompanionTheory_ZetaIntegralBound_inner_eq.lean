-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZetaIntegralBound.inner_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:10:33.474819+00:00
-- url     : https://prove2.me/submissions/d32457d0-e80e-4b6b-a02d-2a4312693265

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_be.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariantStatement
import Definitions.hex_cb.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralDetSecondVectorFiniteStatement
import Definitions.hex_61.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedModulusPowerFiniteStatement
import Definitions.hex_34.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTranslateEntriesBounded
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaMajorantFinite
import Theorems.hex_f8.hex_a3.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_measurable_Af
import Theorems.hex_68.hex_f4.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_measurable_Ck_right
import Theorems.hex_03.hex_3a.Thm_GlobalTheory_CompanionTheory_ZetaIntegralBound_integrand_eq
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_d6.hex_7a.Thm_GlobalTheory_CompanionTheory_GJHaar_integrand_eq
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZetaIntegralBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.ZetaIntegralBound
theorem _root_.solution (ψ : AddChar F Circle) [SFinite (LFS.hG ψ)] (R B σ ε : ℝ) (g : GL (Fin 2) F) :
    ∫⁻ p, ENNReal.ofReal (wR p) * ENNReal.ofReal (Mj R B σ ε g p) ∂mIw ψ =
      (∫⁻ a, Af B (σ - 2 * ε) a ∂multHaar F) * ((∫⁻ b, Af R (2 * σ) b ∂multHaar F) *
        ∫⁻ k, Ck R ε g k ∂(LFS.hG ψ).restrict (K2 F)) := by
  have hC : Measurable (Ck (F := F) R ε g) := measurable_Ck_right R ε g
  simp_rw [integrand_eq]
  unfold mIw
  rw [lintegral_prod_mul (f := Af B (σ - 2 * ε))
      (g := fun q : Fˣ × GL (Fin 2) F => Af R (2 * σ) q.1 * Ck R ε g q.2)
      (measurable_Af _ _).aemeasurable
      (((measurable_Af _ _).comp measurable_fst).mul (hC.comp measurable_snd)).aemeasurable,
    lintegral_prod_mul (f := Af R (2 * σ)) (g := Ck R ε g)
      (measurable_Af _ _).aemeasurable hC.aemeasurable]
end GlobalTheory.CompanionTheory.ZetaIntegralBound
