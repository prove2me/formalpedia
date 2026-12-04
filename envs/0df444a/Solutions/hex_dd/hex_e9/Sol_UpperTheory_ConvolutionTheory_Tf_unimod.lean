-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Tf.unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:49.638596+00:00
-- url     : https://prove2.me/submissions/882795b1-9572-43fe-bae8-e1347b36c75d

import Mathlib
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_0b.hex_30.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicHaar
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_29.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_Unimod
import Theorems.hex_ea.hex_91.Thm_GroundTheory_Automorphic_AutomorphicForm_isInvInvariant_archGroup
import Theorems.hex_a8.hex_d7.Thm_GroundTheory_Automorphic_AutomorphicForm_isMulRightInvariant_archGroup
import Theorems.hex_aa.hex_ae.Thm_GroundTheory_Automorphic_RightCosetSpace_inv_eq_self_of_isMulRightInvariant
import Theorems.hex_c3.hex_2f.Thm_GroundTheory_Automorphic_Whittaker_isMulRightInvariant_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise
namespace UpperTheory.ConvolutionTheory.Tf
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), (∀ (ν : Measure (archGroup K n)) [ν.IsHaarMeasure], ν.IsMulRightInvariant ∧ ν.IsInvInvariant) ∧
      ∀ (m : Measure (AdelicGLn.FiniteAdelicGL K n)) [m.IsHaarMeasure], m.IsMulRightInvariant ∧ m.IsInvInvariant := by
  intro K _ _ n
  refine ⟨fun ν _ => ⟨isMulRightInvariant_archGroup ν, isInvInvariant_archGroup ν⟩, fun m _ => ?_⟩
  haveI hr : m.IsMulRightInvariant := Whittaker.isMulRightInvariant_finite K n m
  exact ⟨hr, ⟨inv_eq_self_of_isMulRightInvariant m⟩⟩
end UpperTheory.ConvolutionTheory.Tf
