-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Tf.htCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:46:53.392726+00:00
-- url     : https://prove2.me/submissions/999fe7ef-c883-4f7f-b1bf-079bc9f6659b

import Mathlib
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_0b.hex_30.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicHaar
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Definitions.hex_82.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HtCompact
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_55.hex_99.Thm_GroundTheory_Automorphic_AutomorphicForm_height_mul_le
import Theorems.hex_41.hex_ee.Thm_GroundTheory_Automorphic_AutomorphicForm_height_one
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_39.hex_74.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_heightConst
import Theorems.hex_2c.hex_86.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_height_le_of_isCompact
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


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
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (S : Set (AdelicGLn.AdelicGL K n)), IsCompact S → ∃ Y : ℝ, 1 ≤ Y ∧ (∀ g ∈ S, AutomorphicForm.height g ≤ Y) ∧
      ∀ (k : ℕ), ∀ g ∈ S ^ k, AutomorphicForm.height g ≤ Y ^ k := by
  intro K _ _ n S hS
  obtain ⟨M, hM⟩ := CuspidalSpectrum.exists_height_le_of_isCompact hS
  have hC : 1 ≤ AutomorphicForm.heightConst K n := AutomorphicForm.one_le_heightConst
  have hM1 : (1 : ℝ) ≤ max 1 M := le_max_left _ _
  have hM' : ∀ g ∈ S, AutomorphicForm.height g ≤ max 1 M := fun g hg =>
    (hM g hg).trans (le_max_right _ _)
  have hY : 1 ≤ AutomorphicForm.heightConst K n * max 1 M :=
    one_le_mul_of_one_le_of_one_le hC hM1
  refine ⟨AutomorphicForm.heightConst K n * max 1 M, hY, fun g hg => ?_, fun k => ?_⟩
  · exact (hM' g hg).trans (le_mul_of_one_le_left (zero_le_one.trans hM1) hC)
  · induction k with
    | zero =>
      intro g hg
      rw [pow_zero, Set.mem_one] at hg
      rw [hg, AutomorphicForm.height_one, pow_zero]
    | succ k ih =>
      intro g hg
      rw [pow_succ] at hg
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hg
      have h1 := ih a ha
      have h2 := hM' b hb
      have hb0 := (AutomorphicForm.height_pos b).le
      have hC0 : 0 ≤ AutomorphicForm.heightConst K n := zero_le_one.trans hC
      have hP0 : 0 ≤ (AutomorphicForm.heightConst K n * max 1 M) ^ k :=
        pow_nonneg (zero_le_one.trans hY) k
      calc AutomorphicForm.height (a * b)
          ≤ AutomorphicForm.heightConst K n * AutomorphicForm.height a * AutomorphicForm.height b :=
            AutomorphicForm.height_mul_le a b
        _ ≤ AutomorphicForm.heightConst K n * (AutomorphicForm.heightConst K n * max 1 M) ^ k
              * max 1 M :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hC0) h2 hb0 (mul_nonneg hC0 hP0)
        _ = (AutomorphicForm.heightConst K n * max 1 M) ^ (k + 1) := by ring
end UpperTheory.ConvolutionTheory.Tf
