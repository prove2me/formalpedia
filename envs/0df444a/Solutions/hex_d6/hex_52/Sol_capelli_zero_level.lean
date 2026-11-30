-- Prove2me | solution 1 for capelli_zero_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:24:56.922525+00:00
-- url     : https://prove2.me/submissions/4ef29852-35e3-45e8-9452-8444ea280294

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_c8.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZeroLevelIndex_SecondMinorZeroLevelFormula
import Definitions.hex_4b.hex_26.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QnZeroLevel
import Theorems.hex_9d.hex_19.Thm_PI_QnZeroLevelWork_qnZeroLevel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.Q.CapLZero ∧ Formalism.FourierDecayAlt.Q.TLZero :=
  PI.QnZeroLevelWork.qnZeroLevel
