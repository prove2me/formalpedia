-- Prove2me | Theorems.hex_21.hex_d7.Thm_P2M_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_Hecke__5b0038a128c7
-- name    : P2M_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_Hecke__5b0038a128c7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T03:29:36.909834+00:00
-- url     : https://prove2.me/theorems/21d74d46-a9e5-55fd-8f80-20df42c211c7
-- title:
--   P2 M Upper Theory V Z Invariant Submodule Monic Polynomial Hecke  5b0038a128c7: P2 M Upper Theory V Z Invariant Submodule Monic Polynomial Hecke  5b0038a128c7
-- statement:
--   The P2 M Upper Theory V Z Invariant Submodule Monic Polynomial Hecke  5b0038a128c7 construction uses the P2 M Upper Theory V Z Invariant Submodule Monic Polynomial Hecke  5b0038a128c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ChebyshevNormEstimates/HeckeP.lean#L81-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ChebyshevNormEstimates/HeckeP.lean#L81-L96

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_d8.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ConvSpec
import Definitions.hex_a3.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_FlatInt
import Definitions.hex_ab.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAdj
import Definitions.hex_f9.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_HeckeP
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci PositivityTheory.Rg.Fx
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial

theorem P2M_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_Hecke__5b0038a128c7 :
    ForAllC fun K _ _ μ _ _ _ _ _ D _ _ A A' => ∀ P, IsOrthogonalProjectionTwoLines A.J A'.J P →
      (∀ Y : L2 μ →L[ℂ] L2 μ, (∀ u, ∃ u', Y (A.J u) = A.J u') → (∀ u, ∃ u', Y (A'.J u) = A'.J u') →
        (∀ u, ∃ u', ContinuousLinearMap.adjoint Y (A.J u) = A.J u') → (∀ u, ∃ u', ContinuousLinearMap.adjoint Y (A'.J u) = A'.J u') → Y ∘L P = P ∘L Y) ∧
      ∀ f : CC K (2 + 2), D.Hecke f → Rop μ f ∘L P = P ∘L Rop μ f := by sorry

alias «UpperTheory».«V».«Z».«InvariantSubmoduleMonicPolynomial».«Hecke₃» := P2M_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_Hecke__5b0038a128c7
