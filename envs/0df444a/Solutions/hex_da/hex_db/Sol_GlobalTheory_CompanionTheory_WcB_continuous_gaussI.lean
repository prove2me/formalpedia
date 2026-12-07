-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WcB.continuous_gaussI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:02:21.590279+00:00
-- url     : https://prove2.me/submissions/ec0aa5ef-797e-4f66-9e8e-d74b7e03dfa2

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_2f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerContinuityQuadraticExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_47.hex_69.Thm_GlobalTheory_LBC_Inh_continuous_algNorm
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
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
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WcB
namespace GlobalTheory.CompanionTheory.WcB
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (χ : AddChar F Circle), Continuous χ → ∀ (μ : Measure E) [μ.IsAddHaarMeasure] (Φ : E → ℂ), IsLocallyConstant Φ → HasCompactSupport Φ → Continuous fun p : F × E => gaussI χ μ Φ p.1 p.2 := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _ _ χ hχ μ _ Φ hΦ hΦc
  haveI := GroundTheory.LocalField.isModuleTopology F E
  have hc : Continuous (algebraMap F E) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F E)
  have hTr : Continuous (Algebra.trace F E) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.trace F E)
  have hN : Continuous (Algebra.norm F : E → F) := GlobalTheory.LBC.Inh.continuous_algNorm hc
  have hΦ' : Continuous Φ := hΦ.continuous
  have hint : Integrable Φ μ := hΦ'.integrable_of_hasCompactSupport hΦc
  unfold gaussI
  refine continuous_of_dominated (bound := fun u => ‖Φ u‖) ?_ ?_ hint.norm ?_
  · intro p
    refine Continuous.aestronglyMeasurable ?_
    refine Continuous.mul ?_ hΦ'
    refine continuous_subtype_val.comp (hχ.comp ?_)
    exact (continuous_const.mul hN).sub (hTr.comp (continuous_const.mul continuous_id))
  · intro p
    refine Filter.Eventually.of_forall fun u => ?_
    rw [norm_mul, Circle.norm_coe, one_mul]
  · refine Filter.Eventually.of_forall fun u => ?_
    refine Continuous.mul ?_ continuous_const
    refine continuous_subtype_val.comp (hχ.comp ?_)
    exact (continuous_fst.mul continuous_const).sub
      (hTr.comp (continuous_snd.mul continuous_const))
end GlobalTheory.CompanionTheory.WcB
