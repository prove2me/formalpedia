-- Prove2me | Theorems.hex_26.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_H_ae_weighted_iff_ae
-- name    : ReciprocityTheory.L2DbarEstimates.H.ae_weighted_iff_ae
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T10:59:16.059013+00:00
-- url     : https://prove2.me/theorems/26efce7e-795b-5099-b7c5-5ee0b3484204
-- title:
--   H: ae weighted iff ae
-- statement:
--   The H construction uses the ae weighted iff ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/SkodaWeights/WeightedIntegralEqLintegral.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/SkodaWeights/WeightedIntegralEqLintegral.lean#L11-L17

import Definitions.hex_ed.hex_d4.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_SkodaWeightStatement
import Definitions.hex_25.hex_10.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_WeightedIntegralEqLintegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.H
open MeasureTheory ReciprocityTheory.L2DbarEstimates
open scoped ENNReal InnerProductSpace

theorem ReciprocityTheory.L2DbarEstimates.H.ae_weighted_iff_ae (n : ℕ) {M : Type*} [MeasurableSpace M] (z : M → V n) {ψ : M → ℝ}
    (hψ : Measurable ψ) (P : M → Prop) :
    (∀ᵐ x ∂wvol n z ψ, P x) ↔ ∀ᵐ x ∂vol n z, P x := by sorry
