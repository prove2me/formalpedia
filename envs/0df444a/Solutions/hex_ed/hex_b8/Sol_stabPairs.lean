-- Prove2me | solution 1 for stabPairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:11:57.091234+00:00
-- url     : https://prove2.me/submissions/36fe50bf-fdff-4d0f-9dcc-c49ee97f794d

import Definitions.hex_4d.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_Assembly
import Definitions.hex_be.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_ConverseStepOf
import Definitions.hex_d6.hex_15.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_StabPairs
import Theorems.hex_15.hex_0c.Thm_PI_StabPairsW_gram_matrix_invariance
import Theorems.hex_ec.hex_fa.Thm_PI_StabPairsW_stabPairs_of_converse
import Theorems.hex_86.hex_3a.Thm_PI_StabPairs_Conv_converseStep_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : Formalism.FourierDecayAlt.C2.CurvatureConditionOneClauseThree :=
  PI.StabPairsW.stabPairs_of_converse (PI.StabPairs.Conv.converseStep_of PI.StabPairsW.gram_matrix_invariance)
