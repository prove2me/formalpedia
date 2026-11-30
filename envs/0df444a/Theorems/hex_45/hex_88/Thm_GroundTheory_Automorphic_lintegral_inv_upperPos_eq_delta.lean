-- Prove2me | Theorems.hex_45.hex_88.Thm_GroundTheory_Automorphic_lintegral_inv_upperPos_eq_delta
-- name    : GroundTheory.Automorphic.lintegral_inv_upperPos_eq_delta
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:43:47.626237+00:00
-- url     : https://prove2.me/theorems/458878ba-0120-4598-b782-9dc538dd9acd
-- title:
--   Automorphic: lintegral inv upper Pos eq delta
-- statement:
--   The Automorphic construction uses the lintegral inv upper Pos eq delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L293-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L293-L319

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
variable [WellFoundedLT n] [LocallyFiniteOrderBot n] [MeasurableSpace (GL n 𝕜)]
  [BorelSpace (GL n 𝕜)]

theorem GroundTheory.Automorphic.lintegral_inv_upperPos_eq_delta (μB : Measure (upperPosSubgroup n 𝕜))
    [μB.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : upperPosSubgroup n 𝕜 → ℝ≥0∞, Measurable f →
      ∫⁻ b, f b ∂μB.inv = c * ∫⁻ b, (iwasawaDelta (b : GL n 𝕜) : ℝ≥0∞) * f b ∂μB := by sorry
