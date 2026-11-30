-- Prove2me | Theorems.hex_13.hex_10.Thm_PI_SqPairLocal_intMul
-- name    : PI.SqPairLocal.intMul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T08:24:23.819103+00:00
-- url     : https://prove2.me/theorems/13102e2f-a974-527b-a000-87b5ec2e90b0
-- title:
--   Sq Pair Local: int Mul
-- statement:
--   The Sq Pair Local construction uses the int Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/ExistsDenFg.lean#L131-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SquarePairLocal/ExistsDenFg.lean#L131-L148

import Mathlib
import Definitions.hex_77.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_SqPairLocalOfSteps
import Definitions.hex_e7.hex_a2.Def_Lemmata_GeneralBFactLeftBis_Imports
import Definitions.hex_de.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_ExistsDenFg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.SqPairLocal
open PI.SqPair Formalism.L2.PairingIndexBounds.Eq.SqG

theorem PI.SqPairLocal.intMul : IntMul := by sorry
