-- Prove2me | solution 1 for GlobalTheory.HCFCusp.finiteDimensional_cuspSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:51:42.729963+00:00
-- url     : https://prove2.me/submissions/12f1e744-9902-4564-b0f5-4c7540881168

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_22.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspidalFormsGLTotallyComplexStatement
import Definitions.hex_86.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspFormsFixedLevelKtypes
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_c2.hex_e7.Thm_GlobalTheory_OneRep_Repr_add
import Theorems.hex_c4.hex_fc.Thm_GlobalTheory_OneRep_Repr_smul
import Theorems.hex_05.hex_85.Thm_GlobalTheory_OneRep_Repr_zero
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_a8.hex_ea.Thm_GlobalTheory_T_finiteDimensional_cuspidalForms_GL_totallyComplex
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot MeasureTheory Topology
noncomputable section
open GlobalTheory GlobalTheory.HCFCusp
namespace GlobalTheory.HCFCusp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W → ∀ (χ : Module.End ℂ (Sm E a) → ℂ) (N : ℕ) (ν : Measure (Lie E a)), ν.IsAddHaarMeasure → ∀ α : Lie E a → ℂ, IsTest (invSet E a) α → (∀ φ ∈ formsGL E a L W {χ} N, smoothing ν α φ.1 = φ.1) → FiniteDimensional ℂ (Submodule.span ℂ {φ | φ ∈ formsGL E a L W {χ} N ∧ IsCuspidal φ.1}) := by
  intro E _ _ _ a L hL W _ χ N ν _ α _ _
  have hopen : ∀ φ : Sm E a, (∀ k ∈ L, finRep E a k φ = φ) → IsOpen {k | finRep E a k φ = φ} := by
    intro φ hφ
    rw [isOpen_iff_forall_mem_open]
    intro k hk
    refine ⟨(k * ·) '' (L : Set (GL (Fin a) (Af E))), ?_, isOpenMap_mul_left k _ hL, ⟨1, L.one_mem, mul_one k⟩⟩
    rintro _ ⟨l, hl, rfl⟩
    change finRep E a (k * l) φ = φ
    rw [map_mul, Module.End.mul_apply, hφ l hl]
    exact hk
  refine GlobalTheory.T.finiteDimensional_cuspidalForms_GL_totallyComplex E a L hL W ‹_› {χ} (Set.finite_singleton χ) N _
    (Submodule.span_mono fun φ hφ => hφ.1) ?_
  intro φ hφ
  have P : (∀ k ∈ L, finRep E a k φ = φ) ∧ (∀ γ g, φ.1 (ratGL E a γ * g) = φ.1 g) ∧ IsCuspidal φ.1 := by
    induction hφ using Submodule.span_induction with
    | mem x hx => exact ⟨hx.1.2.1, hx.1.1.left, hx.2⟩
    | zero =>
      refine ⟨fun k _ => map_zero _, fun _ _ => rfl, fun r _ _ _ _ μ 𝓕 _ _ g => ?_⟩
      change ∫ z in 𝓕, (0 : ℂ) ∂μ = 0
      exact integral_zero _ _
    | add x y _ _ hx hy =>
      refine ⟨fun k hk => by rw [map_add, hx.1 k hk, hy.1 k hk], fun γ g => ?_, fun r h0 h1 _ _ μ 𝓕 hμ h𝓕 g => ?_⟩
      · change x.1 _ + y.1 _ = x.1 g + y.1 g
        rw [hx.2.1, hy.2.1]
      · haveI := hμ
        have ix := GlobalTheory.CuspRep.CuspidalL2GL.integrableOn_unip
          (ContAut.continuous_of_isOpen_stab E a x (hopen x hx.1)) hx.2.1 μ h𝓕 g
        have iy := GlobalTheory.CuspRep.CuspidalL2GL.integrableOn_unip
          (ContAut.continuous_of_isOpen_stab E a y (hopen y hy.1)) hy.2.1 μ h𝓕 g
        change ∫ z in 𝓕, (x.1 (unip z * g) + y.1 (unip z * g)) ∂μ = 0
        rw [integral_add ix iy, hx.2.2 r h0 h1 μ 𝓕 hμ h𝓕 g, hy.2.2 r h0 h1 μ 𝓕 hμ h𝓕 g, add_zero]
    | smul c x _ hx =>
      refine ⟨fun k hk => by rw [map_smul, hx.1 k hk], fun γ g => ?_, fun r h0 h1 _ _ μ 𝓕 hμ h𝓕 g => ?_⟩
      · change c * x.1 _ = c * x.1 g
        rw [hx.2.1]
      · change ∫ z in 𝓕, c * x.1 (unip z * g) ∂μ = 0
        rw [integral_const_mul, hx.2.2 r h0 h1 μ 𝓕 hμ h𝓕 g, mul_zero]
  exact P.2.2
end GlobalTheory.HCFCusp
