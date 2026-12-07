-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Coordinates.measurable_Pc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:36:34.377487+00:00
-- url     : https://prove2.me/submissions/d851a745-c949-4d06-98b1-77b0a1c30a54

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_36.hex_ae.Thm_GroundTheory_LocalField_measurable_modulus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Coordinates
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable (ν : Measure F) [ν.IsAddHaarMeasure]
namespace GlobalTheory.CompanionTheory.GL2Coordinates
theorem _root_.solution {K : F × F × F × F → ℝ≥0∞} (hK : Measurable K) :
    Measurable fun p : F × F × F × F => Pc K p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hm : Measurable fun x : F => (((modulus x)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (measurable_modulus.inv).coe_nnreal_ennreal
  refine Measurable.ite ?_ measurable_const ?_
  · exact ((measurableSet_singleton (0 : F)).preimage (by fun_prop : Measurable fun p : F × F × F × F => p.2.1)).union
      ((measurableSet_singleton (0 : F)).preimage (by fun_prop : Measurable fun p : F × F × F × F => p.2.2.1))
  · exact (hm.comp (by fun_prop)).mul (hK.comp (by fun_prop))
end GlobalTheory.CompanionTheory.GL2Coordinates
