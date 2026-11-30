-- Prove2me | Theorems.hex_1e.hex_72.Thm_PI_SzEatI_W_card_univ_eq
-- name    : PI.SzEatI.W.card_univ_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:53:30.823745+00:00
-- url     : https://prove2.me/theorems/1e726fbd-ef49-40ee-83c3-779bb9f17d52
-- title:
--   W: card univ eq
-- statement:
--   The W construction uses the card univ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/PrimeWeightedRemainderBound.lean#L17-L19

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
variable {D : D7}

theorem PI.SzEatI.W.card_univ_eq : (Fintype.card (Bool × HH D) : ℝ) = (D.R.f : ℝ) := by sorry
