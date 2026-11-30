-- Prove2me | solution 1 for PI.StabPairsW.stabPairs_of_converse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:49:43.123176+00:00
-- url     : https://prove2.me/submissions/b9c75bb7-dcb1-4149-8f0b-653317d4237e

import Definitions.hex_83.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_StabPairsOf
import Definitions.hex_75.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_Forward
import Definitions.hex_6a.hex_7b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FrameInd
import Definitions.hex_4d.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_Assembly
import Theorems.hex_b4.hex_85.Thm_PI_StabPairsW_stabilizer_pair_formula
import Theorems.hex_eb.hex_f7.Thm_PI_StabPairsW_compDet
import Theorems.hex_12.hex_99.Thm_PI_StabPairsW_mapsStep
import Theorems.hex_8c.hex_3a.Thm_PI_StabPairsW_stabPairs_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.StabPairsW
namespace PI.StabPairsW
theorem _root_.solution (h : ConverseStep) : Formalism.FourierDecayAlt.C2.CurvatureConditionOneClauseThree :=
  stabPairs_of mapsStep stabilizer_pair_formula h compDet
end PI.StabPairsW
