-- Prove2me | Theorems.hex_05.hex_2c.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_omMeas
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.omMeas
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:03:46.062675+00:00
-- url     : https://prove2.me/theorems/052c44a2-4c94-5bc6-9edb-59448a9c773a
-- title:
--   Invariant Submodule Monic Polynomial: om Meas
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the om Meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/BorelHeckeBounds/HeckeShiftSums/OmMeas.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/BorelHeckeBounds/HeckeShiftSums/OmMeas.lean#L21-L44

import Definitions.hex_a9.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_Full
import Definitions.hex_2c.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_HpSpec
import Definitions.hex_4d.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_PkLaws
import Definitions.hex_47.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_LocFin
import Definitions.hex_f7.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_OmMeas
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
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.K
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.omMeas :
    ∀ {K : Type} [Field K] [NumberField K] (T : ℝ), (∀ γ ∈ Gam K (2 + 2), ∀ x : G1 K (2 + 2), Om T (γ * x) ↔ Om T x) ∧ IsClosed {x : G1 K (2 + 2) | Om T x} ∧
      MeasurableSet {y : RightCosetSpace (Gam K (2 + 2)) | Om T (Quotient.out y : G1 K (2 + 2))} := by sorry
