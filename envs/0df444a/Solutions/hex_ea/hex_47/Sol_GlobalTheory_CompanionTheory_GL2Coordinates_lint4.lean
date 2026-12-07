-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Coordinates.lint4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:36:20.192494+00:00
-- url     : https://prove2.me/submissions/d184929b-5d29-40a5-9896-48e7980f6be7

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo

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
namespace GlobalTheory.CompanionTheory.GL2Coordinates
theorem _root_.solution (ν : Measure F) [ν.IsAddHaarMeasure] {K : F × F × F × F → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ p, K p ∂(ν.prod (ν.prod (ν.prod ν))) = ∫⁻ A, ∫⁻ B, ∫⁻ C, ∫⁻ D, K (A, B, C, D) ∂ν ∂ν ∂ν ∂ν := by
  rw [lintegral_prod _ hK.aemeasurable]
  refine lintegral_congr fun A => ?_
  have hA : Measurable fun p : F × F × F => K (A, p) := hK.comp (by fun_prop)
  rw [lintegral_prod _ hA.aemeasurable]
  refine lintegral_congr fun B => ?_
  have hB : Measurable fun p : F × F => K (A, B, p) := hK.comp (by fun_prop)
  rw [lintegral_prod _ hB.aemeasurable]
end GlobalTheory.CompanionTheory.GL2Coordinates
