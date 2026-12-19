-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.famEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:13:39.767225+00:00
-- url     : https://prove2.me/submissions/35058e4a-710e-4a57-8874-1e4e3a67eb30

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_89.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_ActLaws
import Definitions.hex_e4.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ScatOnSpan
import Definitions.hex_ab.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAdj
import Definitions.hex_b3.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_FamEx
import Theorems.hex_be.hex_34.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_left_inv
import Theorems.hex_3a.hex_c7.Thm_Formalism_L2_DIV_exists_left_inv
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_10.hex_8a.Thm_GroundTheory_Automorphic_Whittaker_BiEquivariantSigmaInvariant_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_1a.Thm_UpperTheory_ConvolutionTheory_K_ropAdj
import Theorems.hex_cd.hex_16.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_actLaws
import Theorems.hex_3e.hex_4a.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_scat_on_span
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.BanachRep.comp_apply



set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci PositivityTheory.Rg.Fx
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
theorem _root_.solution :
    (ForAllC fun _ _ _ μ _ _ _ _ _ _ _ _ A A' => TruncCpt μ A A') → UnitB → UnipotentBlockPairs → PositivityTheory.Rg.Tf.IntegralApplyAeEq.Main → FamEx := by
  intro hC hU hF hM K _ _ _ μ _ μ₂ _ τ₁ τ₂ hp D d d' A A' P hP
  obtain ⟨a, β, β', sm, hk, st, ⟨k, c, -⟩, ⟨k', c', -⟩, u, u'⟩ := hU K μ μ₂ τ₁ τ₂ hp D d d' A A'
  obtain ⟨sh, ca⟩ := hF K μ μ₂ τ₁ τ₂ hp D d d' A A'
  have sa : IsSelfAdjoint (Rop μ a) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', UpperTheory.ConvolutionTheory.K.ropAdj, st]
  obtain ⟨N, h1, h2⟩ := scat_on_span hM A.J A'.J P hP sh ca (Rop μ a) β β' k k' u u' sa c c'
    fun T Λ hT hΛ => hC K μ μ₂ τ₁ τ₂ hp D d d' A A' a P Λ T sm hk hP hT hΛ
  refine ⟨N, Module.finrank ℂ (Eu d), ⟨fun f b b' hb hb' => h1 _ b b' hb.1 hb'.1 hb.2.1 hb'.2.1, h2⟩, ?_⟩
  intro Y s s' hs hs' w
  obtain ⟨κ, m1, m2, m3⟩ := (actLaws A.J).2.2.2.2 _ Y β s k c hs
  obtain ⟨κ', n1, n2, n3⟩ := (actLaws A'.J).2.2.2.2 _ Y β' s' k' c' hs'
  have e := h1 _ κ κ' m1 n1 m2 n2 w
  rw [m3, n3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1 _ β β' k k' c c'] at e
  obtain ⟨g, hg⟩ := u.exists_left_inv
  have inv : ∀ x, g (symb β 0 x) = x := fun x => congrArg (fun B : Eu d →L[ℂ] Eu d => B x) hg
  rw [← inv (N _), e, inv]
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
