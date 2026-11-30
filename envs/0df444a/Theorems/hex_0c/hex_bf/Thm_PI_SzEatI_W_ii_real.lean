-- Prove2me | Theorems.hex_0c.hex_bf.Thm_PI_SzEatI_W_ii_real
-- name    : PI.SzEatI.W.ii_real
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:14.861272+00:00
-- url     : https://prove2.me/theorems/0cbfaba0-cf4e-527b-9f19-f8580816c99c
-- title:
--   W: ii real
-- statement:
--   The W construction uses the ii real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L198-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L198-L205

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G

theorem PI.SzEatI.W.ii_real (lp c6 s p f b : ℝ) (hlp : 0 ≤ lp) (hp : 0 < p) (hs0 : 0 ≤ s) (hs : s ≤ f * (5 * b)) :
    lp * (c6 * s / p) ≤ 5 * |c6| * f * b * (lp / p) := by sorry
