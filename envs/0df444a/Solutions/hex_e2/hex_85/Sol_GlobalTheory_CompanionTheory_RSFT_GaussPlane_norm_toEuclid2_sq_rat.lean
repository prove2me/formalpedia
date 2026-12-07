-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSFT.GaussPlane.norm_toEuclid2_sq_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:25:43.95235+00:00
-- url     : https://prove2.me/submissions/f4edccec-230f-403e-b8a5-6c97621dd1f3

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
import Definitions.hex_8f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMixedToEuclideanConjSqRat
import Theorems.hex_58.hex_c8.Thm_GlobalTheory_CompanionTheory_RSFT_GaussPlane_norm_mixedToEuclidean_sq_rat
import Theorems.hex_e4.hex_2c.Thm_GroundTheory_Automorphic_Adele2_toEuclid2_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 vecAt awayIntegral awayBox)
open GroundTheory.Automorphic.GJMatrix (cosetInd localTensor localFourierPi localMeasurePi)
open Ad3 Ad3.R
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap nonZeroDivisors Classical
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSFT GlobalTheory.CompanionTheory.RSFT.GaussPlane
open NumberField.mixedEmbedding
open scoped FourierTransform RealInnerProductSpace
namespace GlobalTheory.CompanionTheory.RSFT.GaussPlane
theorem _root_.solution (x : Fin 2 → mixedSpace ℚ) :
    ‖Adele2.toEuclid2 ℚ x‖ ^ 2 = ∑ i, ∑ w, (x i).1 w ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Adele2.toEuclid2_apply, WithLp.prod_inner_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Fin.sum_univ_two,
    norm_mixedToEuclidean_sq_rat, norm_mixedToEuclidean_sq_rat]
end GlobalTheory.CompanionTheory.RSFT.GaussPlane
