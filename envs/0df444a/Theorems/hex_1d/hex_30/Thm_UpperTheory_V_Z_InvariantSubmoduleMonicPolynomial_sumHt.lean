-- Prove2me | Theorems.hex_1d.hex_30.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_sumHt
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.sumHt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:43:41.258743+00:00
-- url     : https://prove2.me/theorems/1d301cdf-6fa5-5de7-9c96-fd997273a7a2
-- title:
--   Invariant Submodule Monic Polynomial: sum Ht
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the sum Ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosedKernelMinors/SumField.lean#L151-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosedKernelMinors/SumField.lean#L151-L182

import Definitions.hex_5b.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_UnipotentBlockPairs
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_f2.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_SumField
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
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.sumHt :
    ∀ {K : Type} [Field K] [NumberField K] (n : ℕ), ∃ (N : ℕ) (C : ℝ≥0∞), C ≠ ⊤ ∧ ∀ g : G1 K n,
      ∑' γ : Gam K n, ENNReal.ofReal ((AutomorphicForm.height (((γ : G1 K n) * g : G1 K n) : AdelicGLn.AdelicGL K n) ^ N)⁻¹) ≤ C := by sorry
