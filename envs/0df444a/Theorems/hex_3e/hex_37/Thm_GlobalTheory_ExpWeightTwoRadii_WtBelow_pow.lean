-- Prove2me | Theorems.hex_3e.hex_37.Thm_GlobalTheory_ExpWeightTwoRadii_WtBelow_pow
-- name    : GlobalTheory.ExpWeightTwoRadii.WtBelow.pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T02:26:55.084225+00:00
-- url     : https://prove2.me/theorems/3e3734b5-2c96-5e19-a6ee-b6417c5d3a42
-- title:
--   Wt Below: pow
-- statement:
--   The Wt Below construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdGeExpOfLogSumTwoRadii.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdGeExpOfLogSumTwoRadii.lean#L61-L70

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_1c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdGeExpOfLogSumTwoRadii
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.ExpWeightTwoRadii
variable {C : Type} [Field C] {M : ℕ}

theorem GlobalTheory.ExpWeightTwoRadii.WtBelow.pow {v : AddValuation C (WithTop ℝ)} {ρ : Fin M → ℝ} {D : ℕ}
    {g : MvPowerSeries (Fin M) C} {r : ℝ} (hg0 : constantCoeff g = 0)
    (hg : WtBelow v ρ D g r) {N : ℕ} (hN : 2 ≤ N) :
    WtBelow v ρ (D + 1) (g ^ N) ((N : ℝ) * r) := by sorry
