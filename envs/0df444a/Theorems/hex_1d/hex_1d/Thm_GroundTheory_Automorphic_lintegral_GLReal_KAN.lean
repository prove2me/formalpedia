-- Prove2me | Theorems.hex_1d.hex_1d.Thm_GroundTheory_Automorphic_lintegral_GLReal_KAN
-- name    : GroundTheory.Automorphic.lintegral_GLReal_KAN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:43:19.553734+00:00
-- url     : https://prove2.me/theorems/1d1df9f2-3e71-50c2-8d19-53215e740112
-- title:
--   Automorphic: lintegral GLReal KAN
-- statement:
--   The Automorphic construction uses the lintegral GLReal KAN property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L414-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L414-L426

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [WellFoundedLT n] [LocallyFiniteOrderBot n]

theorem GroundTheory.Automorphic.lintegral_GLReal_KAN (μG : Measure (GL n ℝ)) [μG.IsHaarMeasure]
    (μK : Measure (unitaryGroup n ℝ)) [μK.IsHaarMeasure]
    (μA : Measure (diagPosSubgroup n ℝ)) [μA.IsHaarMeasure]
    (μN : Measure (upperUnipotentSubgroup n ℝ)) [μN.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : GL n ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μG = c * ∫⁻ k, ∫⁻ a, (iwasawaDelta (a : GL n ℝ) : ℝ≥0∞) *
        ∫⁻ u, f (Unitary.toUnits k * a * u) ∂μN ∂μA ∂μK := by sorry
