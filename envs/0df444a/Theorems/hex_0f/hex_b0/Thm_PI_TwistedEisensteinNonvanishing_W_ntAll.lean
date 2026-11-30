-- Prove2me | Theorems.hex_0f.hex_b0.Thm_PI_TwistedEisensteinNonvanishing_W_ntAll
-- name    : PI.TwistedEisensteinNonvanishing.W.ntAll
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T08:30:30.980161+00:00
-- url     : https://prove2.me/theorems/0fb0b4dc-ff73-4c09-a873-e54ff383b24b
-- title:
--   W: nt All
-- statement:
--   The W construction uses the nt All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedEisensteinCoset/TwistedEisensteinOfRemaining.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TwistedEisensteinCoset/TwistedEisensteinOfRemaining.lean#L10-L10

import Definitions.hex_3b.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_TwistedEisensteinOfHypotheses
import Definitions.hex_aa.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_ChangeVariablesDeterminantOne
import Definitions.hex_a6.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_JacobianTransformationLaw
import Definitions.hex_ce.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_IntegralApproximationByInteger
import Definitions.hex_10.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_UnfoldingMatrixFreeCoordinate
import Definitions.hex_42.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_FreeCoordinateAffineInvertible
import Definitions.hex_9e.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedEisensteinCoset_TwistedEisensteinOfRemaining
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.TwistedEisensteinNonvanishing PI.TwistedEisensteinNonvanishing.W

theorem PI.TwistedEisensteinNonvanishing.W.ntAll : NTAll := by sorry
