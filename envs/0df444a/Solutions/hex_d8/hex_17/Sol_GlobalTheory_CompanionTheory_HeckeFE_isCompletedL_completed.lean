-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeFE.isCompletedL_completed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:16:56.254902+00:00
-- url     : https://prove2.me/submissions/84905957-0c24-4a6e-9eda-901033eafc5f

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_f5.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCMTypeEmbedding_6f94135743cd969d
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_32.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousIdeleCircle
import Definitions.hex_22.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeCharacterConductorExponentStatement
import Definitions.hex_3c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CmHeckeCharacterInfinityTypeStatement
import Definitions.hex_ec.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CmHeckeCharacterNotNormPowerStatement
import Definitions.hex_1b.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeLFunctionEulerProductStatement
import Definitions.hex_a2.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalAdditiveCharacterEqAdelicStatement
import Definitions.hex_b3.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteEpsilonFactorDependenceOnSStatement
import Definitions.hex_7a.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HaarIntegralIntegersFiniteSumStatement
import Definitions.hex_3f.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeGaussSumLocalTermStatement
import Definitions.hex_8c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HeckeTateFunctionalEquation
import Theorems.hex_ad.hex_75.Thm_GlobalTheory_CompanionTheory_HeckeFE_L_notPow
import Theorems.hex_69.hex_34.Thm_GlobalTheory_CompanionTheory_HeckeFE_L_euler
import Theorems.hex_91.hex_4f.Thm_GlobalTheory_CompanionTheory_HeckeFE_gammaFactor_toHecke
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_ec.hex_83.Thm_Formalism_L2_NC_HC_At_mul
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_GalChar_AlmostIn_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_Mem_Chr_unif_spec
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_16.hex_c4.Thm_GroundTheory_Global_HeckeCharacter_completedLFunction_eq
import Theorems.hex_d4.hex_ce.Thm_GroundTheory_Global_HeckeCharacter_differentiable_completedLFunction
import Theorems.hex_63.hex_1f.Thm_GroundTheory_Global_HeckeCharacter_discrNormConductor_pos
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps GlobalTheory.CompanionTheory.HeckeBridge
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar)
open Formalism.L2.Host (unif atFin unif_spec)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeFE
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I] {φ : I → E →+* ℂ} [IsTotallyComplex E] {χ : HChar E} {n : I → ℤ}
namespace GlobalTheory.CompanionTheory.HeckeFE
theorem _root_.solution (hφ : IsCMType φ) (hu : IsUnitary χ) (hi : Formalism.L2.Host.HChar.HasInf χ φ n)
    (hn : ∃ i, n i ≠ 0) : IsCompletedL χ n (conductorNormalizedCompletedLFunction χ hu) := by
  have hA : ((toHecke χ hu).discrNormConductor : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (toHecke χ hu).discrNormConductor_pos.ne'
  refine ⟨?_, fun s hs => ⟨_, L_euler χ hu hs, ?_⟩⟩
  · refine Differentiable.mul (fun s => ?_)
      ((toHecke χ hu).differentiable_completedLFunction (L_notPow φ hφ χ hu n hi hn))
    exact ((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl hA)
  · rw [conductorNormalizedCompletedLFunction, (toHecke χ hu).completedLFunction_eq hs, gammaFactor_toHecke hφ hu hi, ← mul_assoc, ← mul_assoc,
      ← Complex.cpow_add _ _ hA, neg_add_cancel, Complex.cpow_zero, one_mul]
end GlobalTheory.CompanionTheory.HeckeFE
