-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaussAvg.gaussI_eq_setIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:39:40.044546+00:00
-- url     : https://prove2.me/submissions/e0fd634b-a4f0-4bca-8c35-2f4a131af371

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_2f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerBoundQuadraticExtension
import Theorems.hex_27.hex_fa.Thm_GlobalTheory_CompanionTheory_GaussAvg_continuous_circle_coe
import Theorems.hex_dd.hex_c3.Thm_GlobalTheory_CompanionTheory_GaussAvg_integral_eq_setIntegral_of_shift
import Theorems.hex_a3.hex_f5.Thm_GlobalTheory_CompanionTheory_GaussAvg_continuous_traceForm
import Theorems.hex_95.hex_7c.Thm_GlobalTheory_CompanionTheory_GaussAvg_continuous_normForm
import Theorems.hex_f3.hex_7d.Thm_GlobalTheory_CompanionTheory_GaussAvg_phase_add
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_LBC_IsTwInt_conj
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussAvg
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
namespace GlobalTheory.CompanionTheory.GaussAvg
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (χ : AddChar F Circle), Continuous χ → ∀ σ : E ≃ₐ[F] E, σ ≠ AlgEquiv.refl → ∀ (μ : Measure E) [μ.IsAddHaarMeasure] (Φ : E → ℂ), IsLocallyConstant Φ → HasCompactSupport Φ → ∀ (κ : F) (ξ : E) (M : AddSubgroup E), IsCompact (M : Set E) → IsOpen (M : Set E) → (∀ r ∈ M, ∀ u, Φ (u + r) = Φ u) → (∀ r ∈ M, χ (κ * Algebra.norm F r) = 1) → gaussI χ μ Φ κ ξ = ∫ u in {u : E | ∀ r ∈ M, χ (Algebra.trace F E ((algebraMap F E κ * σ u - ξ) * r)) = 1}, (χ (κ * Algebra.norm F u - Algebra.trace F E (ξ * u)) : ℂ) * Φ u ∂μ := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _ _ χ hχ σ hσ μ _ Φ hΦl hΦc κ ξ M hMc hMo hΦM hχM
  obtain rfl : σ = conj F E := (eq_one_or_eq_conj σ).resolve_left hσ
  have hN : Continuous (Algebra.norm F : E → F) := continuous_normForm
  have hT : Continuous (Algebra.trace F E) := continuous_traceForm
  have hph : Continuous fun u : E => χ (κ * Algebra.norm F u - Algebra.trace F E (ξ * u)) :=
    hχ.comp ((continuous_const.mul hN).sub (hT.comp (continuous_const.mul continuous_id)))
  have hfc : Continuous fun u : E =>
      (χ (κ * Algebra.norm F u - Algebra.trace F E (ξ * u)) : ℂ) * Φ u :=
    (continuous_circle_coe.comp hph).mul hΦl.continuous
  have hfi : Integrable (fun u : E =>
      (χ (κ * Algebra.norm F u - Algebra.trace F E (ξ * u)) : ℂ) * Φ u) μ :=
    hfc.integrable_of_hasCompactSupport hΦc.mul_left
  refine integral_eq_setIntegral_of_shift μ M hMc hMo _ hfi
    (fun u r => χ (Algebra.trace F E ((algebraMap F E κ * conj F E u - ξ) * r))) ?_ ?_ ?_
  · refine hχ.comp (hT.comp (Continuous.mul ?_ continuous_snd))
    exact (continuous_const.mul (continuous_conj.comp continuous_fst)).sub continuous_const
  · intro u r s
    rw [mul_add, map_add, AddChar.map_add_eq_mul]
  · intro r hr u
    beta_reduce
    rw [phase_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hχM r hr, hΦM r hr, mul_one,
      Circle.coe_mul]
    ring
end GlobalTheory.CompanionTheory.GaussAvg
