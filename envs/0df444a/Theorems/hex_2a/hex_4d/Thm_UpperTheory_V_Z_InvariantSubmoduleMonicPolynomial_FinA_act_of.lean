-- Prove2me | Theorems.hex_2a.hex_4d.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_FinA_act_of
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA.act_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T03:13:05.861404+00:00
-- url     : https://prove2.me/theorems/2a4d25b5-b147-508d-9f9e-28b10663bdca
-- title:
--   Fin A: act of
-- statement:
--   The Fin A construction uses the act of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ChebyshevNormEstimates/FinAct.lean#L82-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/ChebyshevNormEstimates/FinAct.lean#L82-L103

import Definitions.hex_38.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_RepsRight
import Definitions.hex_47.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_LocFin
import Definitions.hex_c9.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_DenseCc
import Definitions.hex_f9.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_HeckeP
import Definitions.hex_91.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_FinAct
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
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA
variable {K : Type} [Field K] [NumberField K]
local notation "pf" => MultiplicityOne.finProj K (2 + 2)
local notation "GF" => AdelicGLn.FiniteAdelicGL K (2 + 2)

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.FinA.act_of {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (J : L V →ₗᵢ[ℂ] H) (Y : H →L[ℂ] H) (T : Finset ℝ) (U : ℝ → V →L[ℂ] V)
    (h : ∀ x, Y (J x) = ∑ t ∈ T, J ((U t).compLpL 2 volume (sh V t x))) : Act J Y fun z => ∑ t ∈ T, Complex.exp (z * t) • U t := by sorry
