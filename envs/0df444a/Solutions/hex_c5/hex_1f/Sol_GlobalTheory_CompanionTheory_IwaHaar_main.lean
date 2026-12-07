-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwaHaar.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:01:41.515201+00:00
-- url     : https://prove2.me/submissions/bde5cd1b-0fdc-450e-8617-a513b30b90ee

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Theorems.hex_2e.hex_f7.Thm_GlobalTheory_CompanionTheory_IwaHaar_measure_eq_of_coset
import Theorems.hex_e6.hex_74.Thm_GlobalTheory_CompanionTheory_IwaHaar_lintegral_iwM
import Theorems.hex_d0.hex_c8.Thm_GlobalTheory_CompanionTheory_IwaHaar_mp_restrict_left
import Theorems.hex_10.hex_cd.Thm_GlobalTheory_CompanionTheory_IwaHaar_iwM_right
import Theorems.hex_cd.hex_dc.Thm_GlobalTheory_CompanionTheory_IwaHaar_iwM_coset
import Theorems.hex_00.hex_2e.Thm_GlobalTheory_CompanionTheory_IwaHaar_iwM_K
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_dd.hex_06.Thm_GroundTheory_LocalField_selfDualMeasure_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory.CompanionTheory.IwaHaar
namespace GlobalTheory.CompanionTheory.IwaHaar
theorem _root_.solution : ForS fun F _ _ _ _ _ _ ψ => ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
    ∀ f : GL (Fin 2) F → ENNReal, Measurable f →
      ∫⁻ p, ∫⁻ x, ENNReal.ofReal (wR p) * f (uni2 x * hI p) ∂selfDualMeasure ψ ∂mIw ψ =
        c * ∫⁻ g, f g ∂LFS.hG ψ := by
  intro F _ _ _ _ _ _ ψ _
  haveI := haar_inst ψ
  haveI := right_inst ψ
  haveI := finite_restrict ψ
  haveI : SecondCountableTopology (GL (Fin 2) F) := GlobalTheory.CompanionTheory.LocalTestVectors.secondCountable_GL2
  have hO : selfDualMeasure ψ (𝒪[F] : Set F) ≠ 0 := by
    rw [selfDualMeasure_integers]
    exact ENNReal.coe_ne_zero.2 (selfDualMeasure_coeff_ne_zero ψ)
  have hT : selfDualMeasure ψ (𝒪[F] : Set F) ≠ ⊤ := by
    rw [selfDualMeasure_integers]
    exact ENNReal.coe_ne_top
  refine ⟨_, hO, hT, fun f hf => ?_⟩
  have hM : iwM ψ = selfDualMeasure ψ (𝒪[F] : Set F) • LFS.hG ψ := by
    refine measure_eq_of_coset (GLnLocal.integralGL F 2) (GLnLocal.isOpen_integralGL F 2)
      ((LFS.hG ψ).restrict (K2 F)) ?_ (ae_restrict_mem (GLnLocal.isOpen_integralGL F 2).measurableSet)
      (fun k hk => (mp_restrict_left ψ hk).map_eq) _ _ (fun k hk => iwM_right ψ hk) ?_ ?_
    · rw [Measure.restrict_apply_univ]
      exact ((GLnLocal.isOpen_integralGL F 2).measure_pos _ ⟨1, one_mem _⟩).ne'
    · intro k hk
      rw [Measure.map_smul, map_mul_right_eq_self]
    · intro g
      rw [iwM_coset, iwM_K, Measure.smul_apply, smul_eq_mul]
      congr 1
      exact (measure_preimage_mul (LFS.hG ψ) g⁻¹ _).symm
  have := lintegral_iwM ψ hf
  rw [hM, lintegral_smul_measure, smul_eq_mul] at this
  exact this.symm.trans rfl
end GlobalTheory.CompanionTheory.IwaHaar
