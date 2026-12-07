-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.continuous_godement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:25:04.649433+00:00
-- url     : https://prove2.me/submissions/4fca2e44-aa76-408a-8d23-706be3f6b250

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_diag_mul
import Theorems.hex_32.hex_c6.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_psiC
import Theorems.hex_14.hex_f2.Thm_GlobalTheory_CompanionTheory_GodementFE_continuous_vec
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul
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
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution (f : SchwartzMap (Fin 2 → ℂ) ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous fun p : (ℂ × ℂ) × ℂ =>
      f (Matrix.vecMul ![p.1.2, p.1.2 * p.2] (d2 p.1.1 * g)) * psiC (-p.2) := by
  refine Continuous.mul (f.continuous.comp (Continuous.matrix_vecMul ?_ ?_))
    (continuous_psiC.comp (by fun_prop))
  · exact continuous_vec.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
  · exact (continuous_diag_mul g).comp (by fun_prop)
end GlobalTheory.CompanionTheory.GodementFE
