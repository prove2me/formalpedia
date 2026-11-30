-- Prove2me | Theorems.hex_25.hex_4d.Thm_GlobalTheory_LowestBound_minorProd_scale
-- name    : GlobalTheory.LowestBound.minorProd_scale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:42:11.168915+00:00
-- url     : https://prove2.me/theorems/254dcf1a-a9b6-5049-a117-8204e95bc63f
-- title:
--   Lowest Bound: minor Prod scale
-- statement:
--   The Lowest Bound construction uses the minor Prod scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExtendByZeroAntitoneOffBreak.lean#L121-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExtendByZeroAntitoneOffBreak.lean#L121-L138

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

theorem GlobalTheory.LowestBound.minorProd_scale {r : ℕ} (la : Fin r → ℤ) (Y Y' : Matrix (Fin r) (Fin r) ℂ) (t : Fin r → ℂ)
    (ht : ∀ i, t i ≠ 0) (h : ∀ k : Fin (r + 1), lminor Y' k =
      lminor Y k * ∏ j : Fin k, t (Fin.castLE (Nat.le_of_lt_succ k.isLt) j)) :
    minorProd la Y' = (∏ i, t i ^ la i) * minorProd la Y := by sorry
