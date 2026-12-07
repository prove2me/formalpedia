-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitGauss.integrable_char_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:12:48.430482+00:00
-- url     : https://prove2.me/submissions/337e9fd3-c60f-4bab-a035-abeedc90391a

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_d0.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCharMul
import Theorems.hex_fc.hex_04.Thm_GlobalTheory_CompanionTheory_SplitGauss_continuous_char
import Theorems.hex_af.hex_f5.Thm_GlobalTheory_CompanionTheory_PureTensor_LCC_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_32.hex_4a.Thm_GroundTheory_LocalField_IsElementaryAt_mono
import Theorems.hex_a5.hex_1d.Thm_GroundTheory_LocalField_IsElementary_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitGauss
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.SplitGauss
theorem _root_.solution {χ : AddChar F Circle} (hχ : Continuous χ) {ν : Measure (F × F)}
    {k : F × F → F} (hk : Continuous k) {h : F × F → ℂ} (hh : Integrable h ν) :
    Integrable (fun u => (χ (k u) : ℂ) * h u) ν := by
  refine hh.mono ((continuous_char hχ hk).aestronglyMeasurable.mul hh.1) (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul, Circle.norm_coe, one_mul]
end GlobalTheory.CompanionTheory.SplitGauss
