-- Prove2me | Theorems.hex_20.hex_64.Thm_UpperTheory_V_Z_IntegralApplyAeEq_convLaws
-- name    : UpperTheory.V.Z.IntegralApplyAeEq.convLaws
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:06:57.156599+00:00
-- url     : https://prove2.me/theorems/2064823d-11f9-45e3-82a9-f42c075fa757
-- title:
--   Integral Apply Ae Eq: conv Laws
-- statement:
--   The Integral Apply Ae Eq construction uses the conv Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/ConvLaws.lean#L15-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ScatteringLimits/ConvolutionSpectra/ConvLaws.lean#L15-L88

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_d8.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ConvSpec
import Definitions.hex_28.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_CutLaws
import Definitions.hex_a9.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ConvLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic PositivityTheory.Rg.Tf.IntegralApplyAeEq Set Filter Topology UpperTheory.V.Z.IntegralApplyAeEq
open scoped InnerProductSpace FourierTransform ComplexConjugate

theorem UpperTheory.V.Z.IntegralApplyAeEq.convLaws :
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W] (κ : ℝ → V →L[ℂ] W), Ker κ → (∀ a : ℝ, conv κ ∘L sh V a = sh W a ∘L conv κ) ∧
      (∀ ρ T : ℝ, (∀ t, ρ < |t| → κ t = 0) → cut W (Ioi (T + ρ)) ∘L conv κ ∘L cut V (Iic T) = 0) ∧
      ∀ p : L V, Bdd p → Bdd (conv κ p) ∧ ∫ x, conv κ p x = symb κ 0 (∫ x, p x) := by sorry
