-- Prove2me | Theorems.hex_04.hex_21.Thm_GlobalTheory_LowestBound_differentiableAt_prod
-- name    : GlobalTheory.LowestBound.differentiableAt_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:42:17.556487+00:00
-- url     : https://prove2.me/theorems/0421837c-1a8f-56a9-92c5-03a0f1acb019
-- title:
--   Lowest Bound: differentiable At prod
-- statement:
--   The Lowest Bound construction uses the differentiable At prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExtendByZeroAntitoneOffBreak.lean#L218-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExtendByZeroAntitoneOffBreak.lean#L218-L225

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LowestWeightFunctionMulEq
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsOrthonormalOfLinearIndependent
import Definitions.hex_71.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExtendByZeroAntitoneOffBreak
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.LowestBound

theorem GlobalTheory.LowestBound.differentiableAt_prod {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (s : Finset ι)
    {g : ι → V → ℂ} {y : V} (h : ∀ i ∈ s, DifferentiableAt ℂ (g i) y) :
    DifferentiableAt ℂ (fun x => ∏ i ∈ s, g i x) y := by sorry
