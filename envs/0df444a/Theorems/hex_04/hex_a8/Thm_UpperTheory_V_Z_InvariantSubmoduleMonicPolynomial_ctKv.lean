-- Prove2me | Theorems.hex_04.hex_a8.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_ctKv
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.ctKv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:00:37.175815+00:00
-- url     : https://prove2.me/theorems/04a8d541-bdb4-5555-8dbb-47ca1eba5485
-- title:
--   Invariant Submodule Monic Polynomial: ct Kv
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the ct Kv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/BorelHeckeBounds/HeckeShiftSums/UnipMemIff.lean#L102-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/BorelHeckeBounds/HeckeShiftSums/UnipMemIff.lean#L102-L123

import Definitions.hex_a9.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_Full
import Definitions.hex_4b.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KvCont
import Definitions.hex_10.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAe
import Definitions.hex_4d.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_PkLaws
import Definitions.hex_2b.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_AdMeas
import Definitions.hex_f5.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IntegralUnipFundamentalDomainCompLatticePreservi
import Definitions.hex_8d.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_UnipMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GroundTheory.Automorphic.CuspidalProjection
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.K
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.ctKv :
    ∀ {K : Type} [Field K] [NumberField K] (μ : Measure (G1 K (2 + 2))) [μ.IsHaarMeasure] (a : CC K (2 + 2)), (∀ r, ∃ kc : G1 K (2 + 2) → L2 μ, Continuous kc ∧ ∀ φ z, ⟪kc z, φ⟫_ℂ = ct r (rc μ a φ) z) ∧
      ∀ φ : L2 μ, Continuous (rc μ a φ) ∧ Reps μ (Rop μ a φ) (rc μ a φ) ∧ (∀ γ ∈ Gam K (2 + 2), ∀ x, rc μ a φ (γ * x) = rc μ a φ x) ∧
        (∀ γ ∈ PK K, ∀ z, ct 2 (rc μ a φ) (γ * z) = ct 2 (rc μ a φ) z) ∧ ∀ X z, ct 2 (rc μ a φ) (nn X * z) = ct 2 (rc μ a φ) z := by sorry
