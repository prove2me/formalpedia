-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Tf.ampComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:00:42.340942+00:00
-- url     : https://prove2.me/submissions/086e554c-5bf1-45d8-b71b-481be1baf589

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_c1.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LactConv
import Definitions.hex_50.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopLevel
import Definitions.hex_67.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TsphComm
import Definitions.hex_f0.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_AmpComm
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_a0.hex_57.Thm_GlobalTheory_Doubling_IsIwasawa_norm_le
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_da.hex_bb.Thm_GlobalTheory_LFun_Bounded_norm_le
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6f.hex_db.Thm_GroundTheory_Automorphic_AdelicGLn_isCompact_integralFiniteGL
import Theorems.hex_d7.hex_9e.Thm_GroundTheory_Automorphic_AdelicGLn_mem_integralFiniteGL_iff_forall
import Theorems.hex_f3.hex_be.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_finEmb
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_78.hex_46.Thm_UpperTheory_ConvolutionTheory_Tf_commPrj
import Theorems.hex_c1.hex_3d.Thm_UpperTheory_ConvolutionTheory_Tf_hopBasic
import Theorems.hex_af.hex_04.Thm_UpperTheory_ConvolutionTheory_Tf_hopLevel
import Theorems.hex_31.hex_63.Thm_UpperTheory_ConvolutionTheory_Tf_lactConv
import Theorems.hex_96.hex_04.Thm_UpperTheory_ConvolutionTheory_Tf_lactSpec
import Theorems.hex_0d.hex_a8.Thm_UpperTheory_ConvolutionTheory_Tf_opAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory NumberField IsDedekindDomain MvPolynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise
private theorem finAt_mem_of_integral {K : Type} [Field K] [NumberField K] {n : ℕ} (w : Pl K)
    {u : AdelicGLn.FiniteAdelicGL K n} (hu : u ∈ AdelicGLn.integralFiniteGL K n) :
    finAt w (finEmb K n u) ∈ GLnLocal.integralGL (w.adicCompletion K) n := by
  have e : finAt w (finEmb K n u) = AdelicGLn.finiteRestrictedEquiv K n u w := by
    show (AdelicGLn.finiteRestrictedEquiv K n (AdelicGLn.prodEquiv K n (finEmb K n u)).2) w = _
    rw [prodEquiv_finEmb]
  rw [e]
  exact (AdelicGLn.mem_integralFiniteGL_iff_forall K n).1 hu w
end

set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise
namespace UpperTheory.ConvolutionTheory.Tf
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (𝔞 : Amp μ),
      (∀ τ i, zc τ i ∈ Subalgebra.center ℂ (UC K n)) →
      0 ≤ 𝔞.A ∧ ‖𝔞.A‖ ≤ 1 ∧ (∀ v, 𝔞.A v ∈ fixF μ 𝔞.U) ∧ IsCompact (𝔞.U : Set (AdelicGLn.FiniteAdelicGL K n)) ∧
      (∀ x, Commute 𝔞.A (𝔞.Z x)) ∧ (∀ x y, Commute (𝔞.Z x) (𝔞.Z y)) ∧
      ∀ w ∉ 𝔞.S, ∀ i, Commute 𝔞.A (Tsph μ w i) ∧ ∀ x, Commute (𝔞.Z x) (Tsph μ w i) := by
  intro K _ _ _ n μ _ 𝔞 hz
  obtain ⟨-, -, a1, a2, -, -, -, -, hT⟩ := UpperTheory.ConvolutionTheory.Tf.commPrj K n μ 𝔞.U
  obtain ⟨hconv, -, -, -, -, -, -, -, hρ⟩ := UpperTheory.ConvolutionTheory.Tf.opAlg K n μ 𝔞.ν (Measure.haar : Measure (AdelicGLn.FiniteAdelicGL K n))
  have hA : ∀ β : TI K n, Oinf μ 𝔞.ν β ∘L prj (fixF μ 𝔞.U) = Oinf μ 𝔞.ν β * prj (fixF μ 𝔞.U) := fun _ => rfl
  have hOP : ∀ β : TI K n, Commute (Oinf μ 𝔞.ν β) (prj (fixF μ 𝔞.U)) := fun β => hT _ fun u _ => hρ β u
  have hPP : prj (fixF μ 𝔞.U) * prj (fixF μ 𝔞.U) = prj (fixF μ 𝔞.U) :=
    ContinuousLinearMap.ext fun v => a2 _ (a1 v)
  have hcomp : ∀ β γ : TI K n, conv 𝔞.ν β γ = conv 𝔞.ν γ β →
      Commute (Oinf μ 𝔞.ν β * prj (fixF μ 𝔞.U)) (Oinf μ 𝔞.ν γ * prj (fixF μ 𝔞.U)) := by
    intro β γ h
    have e : ∀ β γ : TI K n, (Oinf μ 𝔞.ν β * prj (fixF μ 𝔞.U)) * (Oinf μ 𝔞.ν γ * prj (fixF μ 𝔞.U)) =
        Oinf μ 𝔞.ν (conv 𝔞.ν β γ) * prj (fixF μ 𝔞.U) := by
      intro β γ
      rw [(hOP γ).symm.mul_mul_mul_comm, hPP, (hconv β γ).1]
      rfl
    show _ * _ = _ * _
    rw [e, e, h]
  have hs := 𝔞.smooth
  have hl := UpperTheory.ConvolutionTheory.Tf.lactSpec K n 𝔞.a₀ hs
  obtain ⟨-, -, hsm, -, hmul, -⟩ := hl
  have hswap : ∀ u ∈ Subalgebra.center ℂ (UC K n), ∀ β : TI K n, SmoothT β →
      conv 𝔞.ν (lact u 𝔞.a₀) β = conv 𝔞.ν 𝔞.a₀ (lact u β) := fun u hu β hβ =>
    (UpperTheory.ConvolutionTheory.Tf.lactConv K n 𝔞.ν 𝔞.a₀ β hs).2.2 inferInstance hβ u hu
  have hHop : ∀ w ∉ 𝔞.S, ∀ (x : GL (Fin n) (w.adicCompletion K)) (β : TI K n),
      Commute (Oinf μ 𝔞.ν β * prj (fixF μ 𝔞.U)) (Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) x) := by
    intro w hw x β
    have hO := GLnLocal.isOpen_integralGL (w.adicCompletion K) n
    have hC := GLnLocal.isCompact_integralGL (w.adicCompletion K) n
    have hUc : IsCompact (𝔞.U : Set (AdelicGLn.FiniteAdelicGL K n)) :=
      (AdelicGLn.isCompact_integralFiniteGL K n).of_isClosed_subset (𝔞.U.isClosed_of_isOpen 𝔞.isOpen) 𝔞.le
    have h1 : Commute (Oinf μ 𝔞.ν β) (Hop μ w (GLnLocal.integralGL (w.adicCompletion K) n) x) :=
      (UpperTheory.ConvolutionTheory.Tf.hopBasic K n μ w _ x hO hC).2.2.2.2.1 _ fun g => hρ β _
    have h2 := (UpperTheory.ConvolutionTheory.Tf.hopLevel K n μ (Measure.haar : Measure (AdelicGLn.FiniteAdelicGL K n)) w _ x 𝔞.U hO hC 𝔞.isOpen hUc
      (𝔞.max w hw) fun u hu => finAt_mem_of_integral w (𝔞.le hu)).1
    exact h1.mul_left h2.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos : (Oinf μ 𝔞.ν 𝔞.a₀).IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive _).1 𝔞.pos
    have hadj : ContinuousLinearMap.adjoint (prj (fixF μ 𝔞.U)) = prj (fixF μ 𝔞.U) :=
      (isSelfAdjoint_starProjection _).adjoint_eq
    have h := hpos.conj_adjoint (prj (fixF μ 𝔞.U))
    rw [hadj] at h
    have e : prj (fixF μ 𝔞.U) ∘L Oinf μ 𝔞.ν 𝔞.a₀ ∘L prj (fixF μ 𝔞.U) = 𝔞.A := by
      show prj (fixF μ 𝔞.U) * (Oinf μ 𝔞.ν 𝔞.a₀ * prj (fixF μ 𝔞.U)) = Oinf μ 𝔞.ν 𝔞.a₀ * prj (fixF μ 𝔞.U)
      rw [← mul_assoc, ← (hOP _).eq, mul_assoc, hPP]
    rw [e] at h
    exact (ContinuousLinearMap.nonneg_iff_isPositive _).2 h
  · calc ‖𝔞.A‖ ≤ ‖Oinf μ 𝔞.ν 𝔞.a₀‖ * ‖prj (fixF μ 𝔞.U)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul 𝔞.norm_le (Submodule.starProjection_norm_le _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · intro v
    have e : 𝔞.A v = prj (fixF μ 𝔞.U) (Oinf μ 𝔞.ν 𝔞.a₀ v) :=
      congrArg (fun S : LL μ →L[ℂ] LL μ => S v) (hOP 𝔞.a₀).eq
    rw [e]
    exact a1 _
  · exact (AdelicGLn.isCompact_integralFiniteGL K n).of_isClosed_subset (𝔞.U.isClosed_of_isOpen 𝔞.isOpen) 𝔞.le
  · intro x
    exact hcomp _ _ (hswap _ (hz x.1 x.2) _ hs).symm
  · intro x y
    refine hcomp _ _ ?_
    rw [hswap _ (hz x.1 x.2) _ (hsm _).1, hswap _ (hz y.1 y.2) _ (hsm _).1, ← (hmul _ _).1, ← (hmul _ _).1,
      (Subalgebra.mem_center_iff.1 (hz x.1 x.2) (zc y.1 y.2))]
  · intro w hw i
    refine ⟨(hHop w hw _ _).smul_right _, fun x => (hHop w hw _ _).smul_right _⟩
end UpperTheory.ConvolutionTheory.Tf
