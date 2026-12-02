-- Prove2me | solution 1 for PI.PoleLengthCount.pole_length_bound_of_balls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:53.260731+00:00
-- url     : https://prove2.me/submissions/0cf3e7fb-7cfd-4a09-9c86-980eee886a8c

import Definitions.hex_43.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_AALeAAp
import Definitions.hex_74.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Assemble
import Definitions.hex_77.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
import Definitions.hex_8c.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_PiBallFrom
import Definitions.hex_0b.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Closed
import Definitions.hex_df.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Taylor
import Definitions.hex_0f.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_PiLenHolds
import Definitions.hex_56.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FiltLenF
import Definitions.hex_91.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SumAntidiagonalTuple
import Definitions.hex_33.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_StepsOf
import Theorems.hex_8b.hex_70.Thm_PI_PoleLengthCount_steps_of
import Theorems.hex_f6.hex_6a.Thm_PI_PoleLengthCount_target
import Theorems.hex_46.hex_31.Thm_filtration_length_bound
import Theorems.hex_9c.hex_0d.Thm_sum_antidiagonalTuple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.PoleLengthCount
namespace PI.PoleLengthCount
theorem _root_.solution (hBQ : BallQuot) : PI.LengthPoleInLift := target filtration_length_bound sum_antidiagonalTuple (steps_of hBQ)
end PI.PoleLengthCount
