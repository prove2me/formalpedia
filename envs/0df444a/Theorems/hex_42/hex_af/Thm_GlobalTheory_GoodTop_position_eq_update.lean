-- Prove2me | Theorems.hex_42.hex_af.Thm_GlobalTheory_GoodTop_position_eq_update
-- name    : GlobalTheory.GoodTop.position_eq_update
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:34:26.266995+00:00
-- url     : https://prove2.me/theorems/42af7a08-6bcb-5aba-bf6b-487ba9dfaf1c
-- title:
--   Good Top: position eq update
-- statement:
--   The Good Top construction uses the position eq update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffSlotLinear.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffSlotLinear.lean#L11-L16

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_cf.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffUpdateAddStatement
import Definitions.hex_d4.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffUpdateSmulStatement
import Definitions.hex_f1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffSlotLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.position_eq_update {n : ℕ} {α : Type} [Zero α] (K₁ L K₀ : α) (j : Fin n) :
    intersection_update_fsHerm_neg_one K₁ L K₀ j = Function.update (intersection_update_fsHerm_neg_one K₁ 0 K₀ j) j L := by sorry
