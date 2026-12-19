-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.TY.eig_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T02:39:16.114833+00:00
-- url     : https://prove2.me/submissions/d6465ea9-527b-45ef-be02-56b2a48109fe

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_bf.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactorAlt
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_f8.hex_30.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_FinTens
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_16.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OpBasics
import Definitions.hex_43.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistYA
import Theorems.hex_b6.hex_01.Thm_UpperTheory_ConvolutionTheory_L1_TY_prj_mem
import Theorems.hex_ac.hex_bf.Thm_UpperTheory_ConvolutionTheory_L1_TY_prj_self
import Theorems.hex_20.hex_07.Thm_Formalism_HN_PlaceDecomposition_prj_mem
import Theorems.hex_25.hex_00.Thm_GlobalTheory_IsSaturatedSubmodule_smul_mem_iff
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate InnerProductSpace Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.L1.TY
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace UpperTheory.ConvolutionTheory.L1.TY
theorem _root_.solution {W : Submodule ℂ H} (hW : IsClosed (W : Set H)) {O : H →L[ℂ] H} (hc : Commute O (prj W)) {x : ℝ} (hx : x ≠ 0)
    (v : H) : (O * prj W) v = (x : ℂ) • v ↔ v ∈ W ∧ O v = (x : ℂ) • v := by
  constructor
  · intro h
    have hv : v ∈ W := by
      have h1 : (x : ℂ) • v ∈ W := by rw [← h, hc.eq]; exact prj_mem hW _
      exact (W.smul_mem_iff (Complex.ofReal_ne_zero.2 hx)).1 h1
    exact ⟨hv, by rw [← h, ContinuousLinearMap.mul_apply, prj_self hv]⟩
  · rintro ⟨hv, h⟩
    rw [ContinuousLinearMap.mul_apply, prj_self hv, h]
end UpperTheory.ConvolutionTheory.L1.TY
